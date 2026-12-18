import OMAStatements.S_mo_250179
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Tactic

namespace OMA.S_mo_250179.Proof

open SimpleGraph

/-! ### Basic `walkParity` and cycle lemmas -/

private lemma walkParity_append {V : Type} {G : SimpleGraph V} (σ : V → V → Bool)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkParity σ (p.append q) = xor (walkParity σ p) (walkParity σ q) := by
  induction p with
  | nil => simp [walkParity]
  | cons h p ih =>
    simp only [Walk.cons_append, walkParity, ih, Bool.xor_assoc]

private lemma walkParity_reverse {V : Type} {G : SimpleGraph V} (σ : V → V → Bool)
    (hσ : ∀ u v : V, σ u v = σ v u) {u v : V} (p : G.Walk u v) :
    walkParity σ p.reverse = walkParity σ p := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    rw [Walk.reverse_cons, walkParity_append, ih]
    simp [walkParity, hσ a b, Bool.xor_comm]

private lemma walkParity_of_balanced {V : Type} {G : SimpleGraph V} (σ : V → V → Bool)
    (f : V → Bool) (hf : ∀ u v : V, G.Adj u v → σ u v = xor (f u) (f v))
    {u v : V} (p : G.Walk u v) :
    walkParity σ p = xor (f u) (f v) := by
  induction p with
  | nil => simp [walkParity]
  | @cons a b c h p ih =>
    simp only [walkParity, hf a b h, ih]
    cases f a <;> cases f b <;> cases f c <;> rfl

private lemma dropLast_nodup_of_tail_nodup {V : Type} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (hlen : 1 ≤ c.length) (hnodup : c.support.tail.Nodup) :
    c.support.dropLast.Nodup := by
  have htail_perm : c.support.dropLast.Perm c.support.tail := by
    cases hsup : c.support with
    | nil => exact absurd hsup (Walk.support_ne_nil c)
    | cons a l =>
      cases l with
      | nil =>
        have hlen_s := Walk.length_support c
        rw [hsup] at hlen_s
        simp only [List.length_singleton] at hlen_s
        omega
      | cons b l' =>
        have hhead : a = v₀ := by
          have := Walk.head_support c
          simp [hsup] at this
          exact this
        have hlast : (b :: l').getLast (List.cons_ne_nil _ _) = v₀ := by
          have := Walk.getLast_support c
          simp [hsup] at this
          exact this
        have hdrop : (a :: b :: l').dropLast = a :: (b :: l').dropLast := rfl
        rw [hdrop, List.tail_cons, hhead]
        have hbl : b :: l' = (b :: l').dropLast ++ [(b :: l').getLast (List.cons_ne_nil _ _)] :=
          (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
        conv_rhs => rw [hbl, hlast]
        exact (List.perm_append_singleton v₀ (b :: l').dropLast).symm
  exact htail_perm.nodup_iff.mpr hnodup

private lemma getVert_inj_of_tail_nodup {V : Type} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (hlen : 1 ≤ c.length) (hnodup : c.support.tail.Nodup)
    {i j : ℕ} (hi : i < c.length) (hj : j < c.length) (heq : c.getVert i = c.getVert j) :
    i = j := by
  have hdrop := dropLast_nodup_of_tail_nodup c hlen hnodup
  have hlen_drop : c.support.dropLast.length = c.length := by
    simp [List.length_dropLast, Walk.length_support]
  have h1 : c.support.dropLast[i]'(by omega) = c.getVert i := by
    rw [List.getElem_dropLast, c.getVert_eq_support_getElem (by omega)]
  have h2 : c.support.dropLast[j]'(by omega) = c.getVert j := by
    rw [List.getElem_dropLast, c.getVert_eq_support_getElem (by omega)]
  rw [← h1, ← h2] at heq
  exact (List.Nodup.getElem_inj_iff hdrop).mp heq

private lemma edges_getElem_eq {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i < p.edges.length) :
    p.edges[i] = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons h p ih =>
    cases i with
    | zero => simp [Walk.edges_cons, Walk.getVert_zero, Walk.getVert_cons_succ]
    | succ k =>
      simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih k (by simpa using hi)

private lemma isCycle_of_tail_nodup {V : Type} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (hlen : 3 ≤ c.length) (hnodup : c.support.tail.Nodup) :
    c.IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, by intro hnil; simp [hnil] at hlen, hnodup⟩
  rw [Walk.isTrail_def, List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  have hiL : i < c.length := by simpa [Walk.length_edges] using hi
  have hjL : j < c.length := by simpa [Walk.length_edges] using hj
  dsimp only at heq
  rw [edges_getElem_eq c i hi, edges_getElem_eq c j hj, Sym2.eq_iff] at heq
  ext
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact getVert_inj_of_tail_nodup c (by omega) hnodup hiL hjL h1
  · by_cases hj1 : j + 1 < c.length
    · have hij1 : i = j + 1 := getVert_inj_of_tail_nodup c (by omega) hnodup hiL hj1 h1
      by_cases hi1 : i + 1 < c.length
      · have hi1j : i + 1 = j := getVert_inj_of_tail_nodup c (by omega) hnodup hi1 hjL h2
        omega
      · have hi_last : i + 1 = c.length := by omega
        rw [hi_last, Walk.getVert_length] at h2
        have h2' : c.getVert 0 = c.getVert j := by rw [Walk.getVert_zero]; exact h2
        have hj0 : 0 = j := getVert_inj_of_tail_nodup c (by omega) hnodup (by omega) hjL h2'
        omega
    · have hj_last : j + 1 = c.length := by omega
      rw [hj_last, Walk.getVert_length] at h1
      have h1' : c.getVert i = c.getVert 0 := by rw [Walk.getVert_zero]; exact h1
      have hi0 : i = 0 := getVert_inj_of_tail_nodup c (by omega) hnodup hiL (by omega) h1'
      rw [hi0] at h2
      have h1j : 1 = j := getVert_inj_of_tail_nodup c (by omega) hnodup (by omega) hjL h2
      omega

/-! ### Cycle -> `K₃` minor and odd cycle -> `odd-K₃` signed minor -/

private lemma cycle_to_minor {V : Type} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (hc : c.IsCycle) :
    IsMinor (⊤ : SimpleGraph (Fin 3)) G := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  let L := c.length
  have hdistinct : ∀ i j : ℕ, i < L → j < L → i ≠ j → c.getVert i ≠ c.getVert j :=
    fun i j hi hj hij heq => hij (getVert_inj_of_tail_nodup c (by omega) hnodup hi hj heq)
  let φ : Fin 3 → Set V := fun
    | 0 => {c.getVert 0}
    | 1 => {c.getVert 1}
    | 2 => {u | ∃ k, 2 ≤ k ∧ k < L ∧ u = c.getVert k}
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro w
    fin_cases w
    · exact ⟨c.getVert 0, rfl⟩
    · exact ⟨c.getVert 1, rfl⟩
    · exact ⟨c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩⟩
  · intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    fin_cases w₁ <;> fin_cases w₂ <;> simp_all only [ne_eq, not_true_eq_false, φ,
      Set.mem_singleton_iff, Set.mem_setOf_eq]
    · exact hdistinct 0 1 (by omega) (by omega) (by omega) hu₂
    · rcases hu₂ with ⟨k, hk2, hkL, heq⟩
      exact hdistinct 0 k (by omega) hkL (by omega) heq
    · exact hdistinct 1 0 (by omega) (by omega) (by omega) hu₂
    · rcases hu₂ with ⟨k, hk2, hkL, heq⟩
      exact hdistinct 1 k (by omega) hkL (by omega) heq
    · rcases hu₁ with ⟨k, hk2, hkL, heq⟩
      exact hdistinct 0 k (by omega) hkL (by omega) heq
    · rcases hu₁ with ⟨k, hk2, hkL, heq⟩
      exact hdistinct 1 k (by omega) hkL (by omega) heq
  · intro w
    fin_cases w
    · haveI : Nonempty (φ 0) := ⟨⟨c.getVert 0, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      have : x = y := Subtype.ext (x.2.trans y.2.symm)
      rw [this]
    · haveI : Nonempty (φ 1) := ⟨⟨c.getVert 1, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      have : x = y := Subtype.ext (x.2.trans y.2.symm)
      rw [this]
    · haveI : Nonempty (φ 2) := ⟨⟨c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩⟩⟩
      have hstep : ∀ k (hk2 : 2 ≤ k) (hkL : k < L),
          (G.induce (φ 2)).Reachable ⟨c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩⟩
            ⟨c.getVert k, ⟨k, hk2, hkL, rfl⟩⟩ := by
        intro k hk2 hkL
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 1
          · subst hm; exact Reachable.refl _
          · refine (ih (by omega) (by omega)).trans (Adj.reachable ?_)
            exact c.adj_getVert_succ (by omega)
      refine ⟨fun x y => ?_⟩
      rcases x.2 with ⟨kx, hkx2, hkxL, hxe⟩
      rcases y.2 with ⟨ky, hky2, hkyL, hye⟩
      have hx_eq : x = ⟨c.getVert kx, ⟨kx, hkx2, hkxL, rfl⟩⟩ := Subtype.ext hxe
      have hy_eq : y = ⟨c.getVert ky, ⟨ky, hky2, hkyL, rfl⟩⟩ := Subtype.ext hye
      rw [hx_eq, hy_eq]
      exact (hstep kx hkx2 hkxL).symm.trans (hstep ky hky2 hkyL)
  · intro w₁ w₂ hne
    have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
    have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have hL0 : G.Adj (c.getVert (L - 1)) (c.getVert 0) := by
      have h := c.adj_getVert_succ (i := L - 1) (by omega)
      have hL_eq : L - 1 + 1 = c.length := by omega
      rw [hL_eq, Walk.getVert_length] at h
      rw [Walk.getVert_zero]
      exact h
    fin_cases w₁ <;> fin_cases w₂
    · exact absurd rfl hne
    · exact ⟨c.getVert 0, rfl, c.getVert 1, rfl, h01⟩
    · exact ⟨c.getVert 0, rfl, c.getVert (L - 1), ⟨L - 1, by omega, by omega, rfl⟩, hL0.symm⟩
    · exact ⟨c.getVert 1, rfl, c.getVert 0, rfl, h01.symm⟩
    · exact absurd rfl hne
    · exact ⟨c.getVert 1, rfl, c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩, h12⟩
    · exact ⟨c.getVert (L - 1), ⟨L - 1, by omega, by omega, rfl⟩, c.getVert 0, rfl, hL0⟩
    · exact ⟨c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩, c.getVert 1, rfl, h12.symm⟩
    · exact absurd rfl hne

private lemma minor_K3_implies_not_acyclic {V : Type} {G : SimpleGraph V}
    (h : IsMinor (⊤ : SimpleGraph (Fin 3)) G) : ¬ G.IsAcyclic := by
  rcases h with ⟨φ, _, hdisj, hconn, hadj⟩
  rcases hadj 0 1 (by decide) with ⟨a0, ha0, b1, hb1, e01⟩
  rcases hadj 1 2 (by decide) with ⟨a1, ha1, b2, hb2, e12⟩
  rcases hadj 2 0 (by decide) with ⟨a2, ha2, b0, hb0, e20⟩
  rcases ((hconn 0) ⟨b0, hb0⟩ ⟨a0, ha0⟩).exists_isPath with ⟨p0, hp0⟩
  rcases ((hconn 1) ⟨b1, hb1⟩ ⟨a1, ha1⟩).exists_isPath with ⟨p1, hp1⟩
  rcases ((hconn 2) ⟨b2, hb2⟩ ⟨a2, ha2⟩).exists_isPath with ⟨p2, hp2⟩
  let q0 : G.Walk b0 a0 := p0.map (Embedding.induce (φ 0)).toHom
  let q1 : G.Walk b1 a1 := p1.map (Embedding.induce (φ 1)).toHom
  let q2 : G.Walk b2 a2 := p2.map (Embedding.induce (φ 2)).toHom
  have hq0_path : q0.IsPath := hp0.map Subtype.val_injective
  have hq1_path : q1.IsPath := hp1.map Subtype.val_injective
  have hq2_path : q2.IsPath := hp2.map Subtype.val_injective
  have hmap_mem : ∀ (S : Set V) {a b : S} (p : (G.induce S).Walk a b) (x : V),
      x ∈ (p.map (Embedding.induce S).toHom).support → x ∈ S := by
    intro S a b p x hx
    induction p with
    | @nil u =>
      simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ u.2
    | @cons u v w _ _ ih =>
      simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact u.2
      · exact ih hx'
  have hq0_mem : ∀ x ∈ q0.support, x ∈ φ 0 := fun x hx => hmap_mem (φ 0) p0 x hx
  have hq1_mem : ∀ x ∈ q1.support, x ∈ φ 1 := fun x hx => hmap_mem (φ 1) p1 x hx
  have hq2_mem : ∀ x ∈ q2.support, x ∈ φ 2 := fun x hx => hmap_mem (φ 2) p2 x hx
  let w : G.Walk b0 b0 := q0.append (.cons e01 (q1.append (.cons e12 (q2.append (.cons e20 .nil)))))
  have hsup_eq : w.support = q0.support ++ q1.support ++ q2.support ++ [b0] := by
    simp only [w, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.append_assoc]
  have htail_nodup : w.support.tail.Nodup := by
    have hne0 : q0.support ≠ [] := Walk.support_ne_nil q0
    have hhead0 : q0.support.head hne0 = b0 := Walk.head_support q0
    have hq0_cons : q0.support = b0 :: q0.support.tail := by
      cases h : q0.support with
      | nil => exact absurd h hne0
      | cons a l =>
        have : a = b0 := by simpa [h] using hhead0
        rw [this]; rfl
    have htail_eq : w.support.tail = q0.support.tail ++ q1.support ++ q2.support ++ [b0] := by
      rw [hsup_eq, List.append_assoc, List.append_assoc, hq0_cons, List.cons_append, List.tail_cons]
      simp only [List.append_assoc, List.tail_cons]
    rw [htail_eq]
    have hperm : (q0.support.tail ++ q1.support ++ q2.support ++ [b0]).Perm
        (q0.support ++ q1.support ++ q2.support) := by
      have h1 : (q0.support.tail ++ [b0]).Perm q0.support := by
        rw [hq0_cons]
        exact List.perm_append_singleton b0 q0.support.tail
      have h2 : (q0.support.tail ++ ((q1.support ++ q2.support) ++ [b0])).Perm
          (q0.support.tail ++ ([b0] ++ (q1.support ++ q2.support))) :=
        List.Perm.append_left _ List.perm_append_comm
      have h3 : ((q0.support.tail ++ [b0]) ++ (q1.support ++ q2.support)).Perm
          (q0.support ++ (q1.support ++ q2.support)) :=
        List.Perm.append_right _ h1
      simpa only [List.append_assoc] using h2.trans (by simpa only [List.append_assoc] using h3)
    rw [hperm.nodup_iff, List.nodup_append, List.nodup_append]
    refine ⟨⟨hq0_path.support_nodup, hq1_path.support_nodup, fun x hx0 y hy1 hxy => ?_⟩,
      hq2_path.support_nodup, fun x hx01 y hy2 hxy => ?_⟩
    · subst hxy
      exact Set.disjoint_left.mp (hdisj 0 1 (by decide)) (hq0_mem x hx0) (hq1_mem x hy1)
    · subst hxy
      rcases List.mem_append.mp hx01 with hx0 | hx1
      · exact Set.disjoint_left.mp (hdisj 0 2 (by decide)) (hq0_mem x hx0) (hq2_mem x hy2)
      · exact Set.disjoint_left.mp (hdisj 1 2 (by decide)) (hq1_mem x hx1) (hq2_mem x hy2)
  have hlen3 : 3 ≤ w.length := by
    simp only [w, Walk.length_append, Walk.length_cons, Walk.length_nil]
    omega
  intro hacyc
  exact hacyc w (isCycle_of_tail_nodup w hlen3 htail_nodup)

private lemma part1 (V : Type) (G : SimpleGraph V) :
    ¬ IsMinor (⊤ : SimpleGraph (Fin 3)) G ↔ G.IsAcyclic := by
  constructor
  · intro hnot v c hc
    exact hnot (cycle_to_minor c hc)
  · intro hacyc hmin
    exact minor_K3_implies_not_acyclic hmin hacyc

/-! ### Part 2: Signed characterization -/

private lemma balanced_implies_no_odd_K3 {V : Type} {G : SimpleGraph V} {σ : V → V → Bool}
    (hbal : IsBalanced G σ) :
    ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ := by
  rcases hbal with ⟨f₀, hf₀⟩
  rintro ⟨f, φ, hne, _, hconn, hadj⟩
  let g : V → Bool := fun v => xor (f₀ v) (f v)
  have hsw : ∀ u v : V, G.Adj u v → switchSign σ f u v = xor (g u) (g v) := by
    intro u v huv
    simp only [switchSign, hf₀ u v huv, g]
    cases f₀ u <;> cases f₀ v <;> cases f u <;> cases f v <;> rfl
  have hconst_walk : ∀ (w : Fin 3) {a b : φ w},
      ((evenSubgraph G (switchSign σ f)).induce (φ w)).Walk a b → g a.1 = g b.1 := by
    intro w a b p
    induction p with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      have h1 : switchSign σ f x.1 y.1 = false := hxy.2.1
      rw [hsw x.1 y.1 hxy.1] at h1
      have hgy : g x.1 = g y.1 := by
        cases hgx : g x.1 <;> cases hgy' : g y.1 <;> simp [hgx, hgy'] at h1 <;> rfl
      exact hgy.trans ih
  have hconst : ∀ w : Fin 3, ∀ u v : V, u ∈ φ w → v ∈ φ w → g u = g v := by
    intro w u v hu hv
    rcases (hconn w) ⟨u, hu⟩ ⟨v, hv⟩ with ⟨p⟩
    exact hconst_walk w p
  have hne_g : ∀ w₁ w₂ : Fin 3, w₁ ≠ w₂ →
      ∀ u₁ ∈ φ w₁, ∀ u₂ ∈ φ w₂, g u₁ ≠ g u₂ := by
    intro w₁ w₂ hne_w u₁ hu₁ u₂ hu₂
    rcases hadj w₁ w₂ hne_w with ⟨v₁, hv₁, v₂, hv₂, hadj12, hodd⟩
    rw [hsw v₁ v₂ hadj12] at hodd
    rw [hconst w₁ u₁ v₁ hu₁ hv₁, hconst w₂ u₂ v₂ hu₂ hv₂]
    intro heq
    rw [heq] at hodd
    simp [oddSign] at hodd
  rcases hne 0 with ⟨u0, hu0⟩
  rcases hne 1 with ⟨u1, hu1⟩
  rcases hne 2 with ⟨u2, hu2⟩
  have h01 := hne_g 0 1 (by decide) u0 hu0 u1 hu1
  have h12 := hne_g 1 2 (by decide) u1 hu1 u2 hu2
  have h20 := hne_g 2 0 (by decide) u2 hu2 u0 hu0
  cases h0 : g u0 <;> cases h1 : g u1 <;> cases h2 : g u2 <;> simp_all

private lemma exists_odd_cycle_of_exists_odd_closed {V : Type} {G : SimpleGraph V}
    (σ : V → V → Bool) (hσ : ∀ u v : V, σ u v = σ v u)
    (h : ∃ (v : V) (p : G.Walk v v), walkParity σ p = true) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ walkParity σ c = true := by
  classical
  let P : ℕ → Prop := fun n => ∃ (v : V) (p : G.Walk v v), p.length = n ∧ walkParity σ p = true
  have hP : ∃ n, P n := by
    rcases h with ⟨v, p, hp⟩
    exact ⟨p.length, v, p, rfl, hp⟩
  let n₀ := Nat.find hP
  have hn₀ : P n₀ := Nat.find_spec hP
  have hmin : ∀ m < n₀, ¬ P m := fun m hm => Nat.find_min hP hm
  rcases hn₀ with ⟨v, p, hplen, hpar⟩
  have hlen3 : 3 ≤ p.length := by
    cases p with
    | nil => simp [walkParity] at hpar
    | @cons _ w _ h1 p1 =>
      cases p1 with
      | nil => exact absurd h1 (G.loopless.irrefl v)
      | @cons _ w2 _ h2 p2 =>
        cases p2 with
        | nil =>
          simp only [walkParity, hσ v w, Bool.xor_false, Bool.xor_self] at hpar
          exact absurd hpar (by decide)
        | cons _ _ =>
          simp only [Walk.length_cons]
          omega
  have htail_nodup : p.support.tail.Nodup := by
    by_contra hdup
    -- Find a repeated vertex in p.support.tail
    rw [List.nodup_iff_injective_getElem] at hdup
    unfold Function.Injective at hdup
    push_neg at hdup
    rcases hdup with ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hij⟩
    have hij_val : i ≠ j := fun h => hij (Fin.ext h)
    -- WLOG i < j
    suffices hsplit : ∀ (a b : ℕ) (ha : a < p.support.tail.length) (hb : b < p.support.tail.length),
        a < b → p.support.tail[a] = p.support.tail[b] → False by
      rcases lt_or_gt_of_ne hij_val with hlt | hgt
      · exact hsplit i j hi hj hlt heq
      · exact hsplit j i hj hi hgt heq.symm
    intro a b ha hb hab heq_ab
    have hlen_tail : p.support.tail.length = p.length := by
      simp [List.length_tail, Walk.length_support]
    have haL : a + 1 ≤ p.length := by omega
    have hbL : b + 1 ≤ p.length := by omega
    have hva : p.support.tail[a] = p.getVert (a + 1) := by
      rw [List.getElem_tail, p.getVert_eq_support_getElem haL]
    have hvb : p.support.tail[b] = p.getVert (b + 1) := by
      rw [List.getElem_tail, p.getVert_eq_support_getElem hbL]
    rw [hva, hvb] at heq_ab
    -- Split p at vertex u = p.getVert (a + 1) into three pieces using takeUntil / dropUntil?
    -- Easier: split p at index (a+1) and (b+1) directly by writing a helper `walk_split_at`!
    -- Wait: we can split p at `k = a + 1` into `p₁ : G.Walk v u` (len a+1) and `p₂ : G.Walk u v` (len L-(a+1)),
    -- then split `p₂` at `b - a` into `q₁ : G.Walk u u` (len b-a) and `q₂ : G.Walk u v` (len L-(b+1)).
    -- Then `q₁` is a closed walk of length `b - a` (0 < b - a < L), and `p₁.append q₂` is a closed walk
    -- of length `(a + 1) + (L - (b + 1)) = L - (b - a) < L`!
    -- Wait: what if `b - a = L`? No, `b < L` and `a ≥ 0`, so `b - a < L`!
    have hsplit_len : ∀ {x y : V} (w : G.Walk x y) (k : ℕ), k ≤ w.length →
        ∃ (w₁ : G.Walk x (w.getVert k)) (w₂ : G.Walk (w.getVert k) y),
          w₁.length = k ∧ w₂.length = w.length - k ∧
          walkParity σ w = xor (walkParity σ w₁) (walkParity σ w₂) ∧
          ∀ t ≤ w.length - k, w₂.getVert t = w.getVert (k + t) := by
      intro x y w k hk
      induction w generalizing k with
      | nil =>
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        exact ⟨.nil, .nil, rfl, rfl, rfl, fun t ht => by simp [Nat.le_zero.mp ht]⟩
      | @cons x z y h w' ih =>
        cases k with
        | zero =>
          exact ⟨.nil, .cons h w', rfl, rfl, by simp [walkParity], fun t _ => by simp only [Nat.zero_add]; rfl⟩
        | succ k' =>
          have hk' : k' ≤ w'.length := by simpa using hk
          rcases ih k' hk' with ⟨w₁, w₂, hl1, hl2, hpar', hget⟩
          refine ⟨.cons h w₁, w₂, by simp [hl1], by simp [hl2], ?_, fun t ht => ?_⟩
          · simp only [walkParity, hpar', Bool.xor_assoc]
            rfl
          · simp only [Walk.getVert_cons_succ, Nat.succ_add]
            exact hget t (by simpa using ht)
    rcases hsplit_len p (a + 1) haL with ⟨p₁, p₂, hp1l, hp2l, hp12par, hp2get⟩
    have hba : b - a ≤ p₂.length := by omega
    rcases hsplit_len p₂ (b - a) hba with ⟨q₁, q₂, hq1l, hq2l, hq12par, _⟩
    have hu_eq : p₂.getVert (b - a) = p.getVert (a + 1) := by
      rw [hp2get (b - a) (by omega), show a + 1 + (b - a) = b + 1 by omega, ← heq_ab]
    let q₁' : G.Walk (p.getVert (a + 1)) (p.getVert (a + 1)) := q₁.copy rfl hu_eq
    let q₂' : G.Walk (p.getVert (a + 1)) v := q₂.copy hu_eq rfl
    have hpar_copy : ∀ {x y x' y' : V} (w : G.Walk x y) (hx : x = x') (hy : y = y'),
        walkParity σ (w.copy hx hy) = walkParity σ w := by
      rintro x y _ _ w rfl rfl; rfl
    have hq1'_len : q₁'.length = b - a := by simp [q₁', hq1l]
    have hq2'_len : q₂'.length = p.length - (b + 1) := by simp [q₂', hq2l, hp2l]; omega
    have hq1'_par : walkParity σ q₁' = walkParity σ q₁ := hpar_copy q₁ rfl hu_eq
    have hq2'_par : walkParity σ q₂' = walkParity σ q₂ := hpar_copy q₂ hu_eq rfl
    have hpar_tot : walkParity σ p = xor (walkParity σ (p₁.append q₂')) (walkParity σ q₁') := by
      rw [walkParity_append, hp12par, hq12par, hq1'_par, hq2'_par]
      cases walkParity σ p₁ <;> cases walkParity σ q₁ <;> cases walkParity σ q₂ <;> rfl
    rw [hpar] at hpar_tot
    cases h1 : walkParity σ (p₁.append q₂')
    · rw [h1, Bool.false_xor] at hpar_tot
      exact hmin (b - a) (by omega) ⟨p.getVert (a + 1), q₁', hq1'_len, hpar_tot.symm⟩
    · exact hmin (p₁.append q₂').length (by rw [Walk.length_append, hp1l, hq2'_len]; omega)
        ⟨v, p₁.append q₂', rfl, h1⟩
  exact ⟨v, p, isCycle_of_tail_nodup p hlen3 htail_nodup, hpar⟩

private lemma balanced_iff_even_cycles {V : Type} {G : SimpleGraph V} (σ : V → V → Bool)
    (hσ : ∀ u v : V, σ u v = σ v u) :
    IsBalanced G σ ↔ ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkParity σ c = false := by
  constructor
  · rintro ⟨f, hf⟩ v c _
    rw [walkParity_of_balanced σ f hf c, Bool.xor_self]
  · intro heven
    have hall : ∀ (v : V) (p : G.Walk v v), walkParity σ p = false := by
      intro v p
      by_contra hne
      have htrue : walkParity σ p = true := by cases h : walkParity σ p <;> simp_all
      rcases exists_odd_cycle_of_exists_odd_closed σ hσ ⟨v, p, htrue⟩ with ⟨u, c, hc, hctrue⟩
      rw [heven u c hc] at hctrue
      exact absurd hctrue (by decide)
    -- Define f v = walkParity σ (chosen walk from component representative to v)
    let rep (v : V) : V := (G.connectedComponentMk v).out
    have hreach : ∀ v : V, G.Reachable (rep v) v := fun v => by
      have h : G.connectedComponentMk (rep v) = G.connectedComponentMk v :=
        Quot.out_eq (G.connectedComponentMk v)
      exact ConnectedComponent.exact h
    let f : V → Bool := fun v => walkParity σ (hreach v).some
    refine ⟨f, fun u v huv => ?_⟩
    have hcomp : rep u = rep v := by
      dsimp [rep]
      rw [ConnectedComponent.sound huv.reachable]
    let pu : G.Walk (rep u) u := (hreach u).some
    let pv : G.Walk (rep u) v := hcomp.symm ▸ (hreach v).some
    have hpar_cast : ∀ {r₁ r₂ : V} (hr : r₁ = r₂) (q : G.Walk r₁ v),
        walkParity σ (hr ▸ q) = walkParity σ q := by
      rintro r _ rfl q; rfl
    have hpv_par : walkParity σ pv = f v := hpar_cast hcomp.symm (hreach v).some
    have hclosed := hall (rep u) (pu.append (.cons huv pv.reverse))
    rw [walkParity_append, walkParity, walkParity_reverse σ hσ, hpv_par] at hclosed
    change xor (f u) (xor (σ u v) (f v)) = false at hclosed
    cases hfu : f u <;> cases hfv : f v <;> cases hsuv : σ u v <;> simp_all

private lemma odd_cycle_to_signed_minor {V : Type} {G : SimpleGraph V} (σ : V → V → Bool)
    (hσ : ∀ u v : V, σ u v = σ v u)
    {v₀ : V} (c : G.Walk v₀ v₀) (hc : c.IsCycle) (hodd : walkParity σ c = true) :
    IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ := by
  classical
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  let L := c.length
  have hdistinct : ∀ i j : ℕ, i < L → j < L → i ≠ j → c.getVert i ≠ c.getVert j :=
    fun i j hi hj hij heq => hij (getVert_inj_of_tail_nodup c (by omega) hnodup hi hj heq)
  -- Desired switched parity along edge k (from getVert k to getVert (k+1)):
  -- true for k = 0, true for k = 1, false for 2 ≤ k < L - 1.
  -- Define potential g(k) recursively: g(0) = false, g(k+1) = xor (g k) (xor (σ (v k) (v (k+1))) (target k))
  let target : ℕ → Bool := fun k => if k < 2 then true else false
  let g : ℕ → Bool := fun k => Nat.rec false
    (fun m acc => xor acc (xor (σ (c.getVert m) (c.getVert (m + 1))) (target m))) k
  have hg_step : ∀ m, xor (σ (c.getVert m) (c.getVert (m + 1))) (xor (g m) (g (m + 1))) = target m := by
    intro m
    have hgm : g (m + 1) = xor (g m) (xor (σ (c.getVert m) (c.getVert (m + 1))) (target m)) := rfl
    rw [hgm]
    cases g m <;> cases σ (c.getVert m) (c.getVert (m + 1)) <;> cases target m <;> rfl
  -- Compute xor_{m=0}^{L-1} σ(v_m, v_{m+1}) = walkParity σ c = true
  have hwalk_xor : ∀ {x y : V} (p : G.Walk x y),
      walkParity σ p = (List.range p.length).foldr (fun m acc => xor (σ (p.getVert m) (p.getVert (m + 1))) acc) false := by
    intro x y p
    induction p with
    | nil => rfl
    | cons h p ih =>
      rw [Walk.length_cons, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
      simp only [walkParity, Walk.getVert_zero, Walk.getVert_cons_succ, ih]
  -- Telescope g(k) against prefix parity of c
  have hg_telescope : ∀ k ≤ L,
      g k = xor ((List.range k).foldr (fun m acc => xor (σ (c.getVert m) (c.getVert (m + 1))) acc) false)
                ((List.range k).foldr (fun m acc => xor (target m) acc) false) := by
    intro k _
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.foldr_append, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
      -- Wait: foldr (xor · ·) b l = xor (foldr (xor · ·) false l) b
      have hfold : ∀ (l : List ℕ) (h : ℕ → Bool) (b : Bool),
          l.foldr (fun x acc => xor (h x) acc) b = xor (l.foldr (fun x acc => xor (h x) acc) false) b := by
        intro l h b
        induction l with
        | nil => simp
        | cons a t iht => simp only [List.foldr_cons, iht, Bool.xor_assoc]
      rw [hfold (List.range m) (fun x => σ (c.getVert x) (c.getVert (x + 1))),
          hfold (List.range m) target]
      have hstep' : g (m + 1) = xor (g m) (xor (σ (c.getVert m) (c.getVert (m + 1))) (target m)) := rfl
      rw [hstep', ih (by omega)]
      cases (List.range m).foldr (fun x acc => xor (σ (c.getVert x) (c.getVert (x + 1))) acc) false <;>
        cases (List.range m).foldr (fun x acc => xor (target x) acc) false <;>
        cases σ (c.getVert m) (c.getVert (m + 1)) <;> cases target m <;> rfl
  have htarget_sum : ∀ k, 2 ≤ k → (List.range k).foldr (fun m acc => xor (target m) acc) false = false := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 1
      · subst hm; decide
      · rw [List.range_succ, List.foldr_append]
        simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
        have htm : target m = false := by simp [target]; omega
        rw [htm, ih (by omega)]
  have hgL : g L = true := by
    rw [hg_telescope L le_rfl, ← hwalk_xor c, hodd, htarget_sum L (by omega)]
    rfl
  -- Now define f : V → Bool so that f (c.getVert k) = g k for k < L
  let f : V → Bool := fun u =>
    if h : ∃ k, k < L ∧ u = c.getVert k then g h.choose else false
  have hf_val : ∀ k (hk : k < L), f (c.getVert k) = g k := by
    intro k hk
    have hex : ∃ m, m < L ∧ c.getVert k = c.getVert m := ⟨k, hk, rfl⟩
    simp only [f, dif_pos hex]
    have hm_spec := hex.choose_spec
    have hkeq : hex.choose = k :=
      (getVert_inj_of_tail_nodup c (by omega) hnodup hk hm_spec.1 hm_spec.2).symm
    rw [hkeq]
  have hsw_edge : ∀ k, k + 1 < L → switchSign σ f (c.getVert k) (c.getVert (k + 1)) = target k := by
    intro k hk
    simp only [switchSign, hf_val k (by omega), hf_val (k + 1) hk]
    exact hg_step k
  have hsw_last : switchSign σ f (c.getVert (L - 1)) (c.getVert 0) = true := by
    simp only [switchSign, hf_val (L - 1) (by omega), hf_val 0 (by omega)]
    have hstepL := hg_step (L - 1)
    have hL_eq : L - 1 + 1 = L := by omega
    rw [hL_eq, Walk.getVert_length, hgL] at hstepL
    rw [Walk.getVert_zero]
    have htL : target (L - 1) = false := by simp [target]; omega
    rw [htL] at hstepL
    have hg0 : g 0 = false := rfl
    rw [hg0]
    cases h1 : σ (c.getVert (L - 1)) v₀ <;> cases h2 : g (L - 1) <;> simp_all
  have hsw_symm : ∀ u v : V, switchSign σ f u v = switchSign σ f v u := by
    intro u v
    simp only [switchSign, hσ u v, Bool.xor_comm (f u) (f v)]
  let φ : Fin 3 → Set V := fun
    | 0 => {c.getVert 0}
    | 1 => {c.getVert 1}
    | 2 => {u | ∃ k, 2 ≤ k ∧ k < L ∧ u = c.getVert k}
  refine ⟨f, φ, ?_, ?_, ?_, ?_⟩
  · intro w
    fin_cases w
    · exact ⟨c.getVert 0, rfl⟩
    · exact ⟨c.getVert 1, rfl⟩
    · exact ⟨c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩⟩
  · intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    fin_cases w₁ <;> fin_cases w₂ <;> simp_all only [ne_eq, not_true_eq_false, φ,
      Set.mem_singleton_iff, Set.mem_setOf_eq]
    · exact hdistinct 0 1 (by omega) (by omega) (by omega) hu₂
    · rcases hu₂ with ⟨k, hk2, hkL, heq⟩
      exact hdistinct 0 k (by omega) hkL (by omega) heq
    · exact hdistinct 1 0 (by omega) (by omega) (by omega) hu₂
    · rcases hu₂ with ⟨k, hk2, hkL, heq⟩
      exact hdistinct 1 k (by omega) hkL (by omega) heq
    · rcases hu₁ with ⟨k, hk2, hkL, heq⟩
      exact hdistinct 0 k (by omega) hkL (by omega) heq
    · rcases hu₁ with ⟨k, hk2, hkL, heq⟩
      exact hdistinct 1 k (by omega) hkL (by omega) heq
  · intro w
    fin_cases w
    · haveI : Nonempty (φ 0) := ⟨⟨c.getVert 0, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      have : x = y := Subtype.ext (x.2.trans y.2.symm)
      rw [this]
    · haveI : Nonempty (φ 1) := ⟨⟨c.getVert 1, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      have : x = y := Subtype.ext (x.2.trans y.2.symm)
      rw [this]
    · haveI : Nonempty (φ 2) := ⟨⟨c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩⟩⟩
      have hstep : ∀ k (hk2 : 2 ≤ k) (hkL : k < L),
          ((evenSubgraph G (switchSign σ f)).induce (φ 2)).Reachable
            ⟨c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩⟩
            ⟨c.getVert k, ⟨k, hk2, hkL, rfl⟩⟩ := by
        intro k hk2 hkL
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 1
          · subst hm; exact Reachable.refl _
          · refine (ih (by omega) (by omega)).trans (Adj.reachable ?_)
            have htm : target m = false := by simp [target]; omega
            have hev : switchSign σ f (c.getVert m) (c.getVert (m + 1)) = false := by
              rw [hsw_edge m hkL, htm]
            exact ⟨c.adj_getVert_succ (by omega), hev, by rw [hsw_symm]; exact hev⟩
      refine ⟨fun x y => ?_⟩
      rcases x.2 with ⟨kx, hkx2, hkxL, hxe⟩
      rcases y.2 with ⟨ky, hky2, hkyL, hye⟩
      have hx_eq : x = ⟨c.getVert kx, ⟨kx, hkx2, hkxL, rfl⟩⟩ := Subtype.ext hxe
      have hy_eq : y = ⟨c.getVert ky, ⟨ky, hky2, hkyL, rfl⟩⟩ := Subtype.ext hye
      rw [hx_eq, hy_eq]
      exact (hstep kx hkx2 hkxL).symm.trans (hstep ky hky2 hkyL)
  · intro w₁ w₂ hne
    have h01 : G.Adj (c.getVert 0) (c.getVert 1) := c.adj_getVert_succ (by omega)
    have h12 : G.Adj (c.getVert 1) (c.getVert 2) := c.adj_getVert_succ (by omega)
    have hL0 : G.Adj (c.getVert (L - 1)) (c.getVert 0) := by
      have h := c.adj_getVert_succ (i := L - 1) (by omega)
      have hL_eq : L - 1 + 1 = c.length := by omega
      rw [hL_eq, Walk.getVert_length] at h
      rw [Walk.getVert_zero]
      exact h
    have hs01 : switchSign σ f (c.getVert 0) (c.getVert 1) = true := by
      rw [hsw_edge 0 (by omega)]; rfl
    have hs12 : switchSign σ f (c.getVert 1) (c.getVert 2) = true := by
      rw [hsw_edge 1 (by omega)]; rfl
    fin_cases w₁ <;> fin_cases w₂
    · exact absurd rfl hne
    · exact ⟨c.getVert 0, rfl, c.getVert 1, rfl, h01, hs01⟩
    · exact ⟨c.getVert 0, rfl, c.getVert (L - 1), ⟨L - 1, by omega, by omega, rfl⟩,
        hL0.symm, by rw [hsw_symm]; exact hsw_last⟩
    · exact ⟨c.getVert 1, rfl, c.getVert 0, rfl, h01.symm, by rw [hsw_symm]; exact hs01⟩
    · exact absurd rfl hne
    · exact ⟨c.getVert 1, rfl, c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩, h12, hs12⟩
    · exact ⟨c.getVert (L - 1), ⟨L - 1, by omega, by omega, rfl⟩, c.getVert 0, rfl, hL0, hsw_last⟩
    · exact ⟨c.getVert 2, ⟨2, le_rfl, by omega, rfl⟩, c.getVert 1, rfl,
        h12.symm, by rw [hsw_symm]; exact hs12⟩
    · exact absurd rfl hne

private lemma part2 (V : Type) (G : SimpleGraph V) (σ : V → V → Bool)
    (hσ : ∀ u v : V, σ u v = σ v u) :
    (¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ ↔ IsBalanced G σ) ∧
    (IsBalanced G σ ↔ ∀ (v : V) (c : G.Walk v v), c.IsCycle → walkParity σ c = false) := by
  have h2 := @balanced_iff_even_cycles V G σ hσ
  refine ⟨⟨?_, balanced_implies_no_odd_K3⟩, h2⟩
  intro hno
  rw [h2]
  intro v c hc
  by_contra hne
  have htrue : walkParity σ c = true := by cases h : walkParity σ c <;> simp_all
  exact hno (odd_cycle_to_signed_minor σ hσ c hc htrue)

/-! ### Part 3: All-odd specialization -/

private lemma part3 (V : Type) (G : SimpleGraph V) :
    ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G oddSign ↔ G.IsBipartite := by
  rw [(part2 V G oddSign (fun _ _ => rfl)).1]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨Coloring.mk (fun v => if f v then (1 : Fin 2) else 0) (fun {u v} huv => ?_)⟩
    have h := hf u v huv
    simp only [oddSign] at h
    cases hfu : f u <;> cases hfv : f v <;> simp_all
  · rintro ⟨c⟩
    refine ⟨fun v => decide (c v = 1), fun u v huv => ?_⟩
    have hne : c u ≠ c v := c.valid huv
    simp only [oddSign]
    have hu : (c u).1 = 0 ∨ (c u).1 = 1 := by omega
    have hv : (c v).1 = 0 ∨ (c v).1 = 1 := by omega
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact absurd (Fin.ext (hu.trans hv.symm)) hne
    · have h1 : c u ≠ 1 := fun h => by have := congr_arg Fin.val h; simp at this; omega
      have h2 : c v = 1 := Fin.ext hv
      simp [h1, h2]
    · have h1 : c u = 1 := Fin.ext hu
      have h2 : c v ≠ 1 := fun h => by have := congr_arg Fin.val h; simp at this; omega
      simp [h1, h2]
    · exact absurd (Fin.ext (hu.trans hv.symm)) hne

/-! ### Part 4: Acyclic graphs forbid `odd-K₃` -/

private lemma part4 (V : Type) (G : SimpleGraph V) (σ : V → V → Bool)
    (hσ : ∀ u v : V, σ u v = σ v u) (hacyc : G.IsAcyclic) :
    ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign G σ := by
  rw [(part2 V G σ hσ).1, (part2 V G σ hσ).2]
  intro v c hc
  exact absurd hc (hacyc c)

/-! ### Part 5: Strict separation on `Kₙ` (`n ≥ 3`) -/

private lemma part5 (n : ℕ) (hn : 3 ≤ n) :
    ¬ IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign (⊤ : SimpleGraph (Fin n)) evenSign ∧
    IsMinor (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin n)) ∧
    IsSignedMinor (⊤ : SimpleGraph (Fin 3)) oddSign (⊤ : SimpleGraph (Fin n)) oddSign := by
  refine ⟨?_, ?_, ?_⟩
  · apply balanced_implies_no_odd_K3
    exact ⟨fun _ => false, fun _ _ _ => rfl⟩
  · let φ : Fin 3 → Set (Fin n) := fun i => {⟨i.1, by omega⟩}
    refine ⟨φ, fun w => ⟨⟨w.1, by omega⟩, rfl⟩, ?_, ?_, ?_⟩
    · intro w₁ w₂ hne
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      have h1 : u = ⟨w₁.1, by omega⟩ := hu₁
      have h2 : u = ⟨w₂.1, by omega⟩ := hu₂
      exact hne (Fin.ext (by simpa using congr_arg Fin.val (h1.symm.trans h2)))
    · intro w
      haveI : Nonempty (φ w) := ⟨⟨⟨w.1, by omega⟩, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      have : x = y := Subtype.ext (x.2.trans y.2.symm)
      rw [this]
    · intro w₁ w₂ hne
      refine ⟨⟨w₁.1, by omega⟩, rfl, ⟨w₂.1, by omega⟩, rfl, ?_⟩
      intro heq
      exact hne (Fin.ext (by simpa using congr_arg Fin.val heq))
  · let φ : Fin 3 → Set (Fin n) := fun i => {⟨i.1, by omega⟩}
    refine ⟨fun _ => false, φ, fun w => ⟨⟨w.1, by omega⟩, rfl⟩, ?_, ?_, ?_⟩
    · intro w₁ w₂ hne
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      have h1 : u = ⟨w₁.1, by omega⟩ := hu₁
      have h2 : u = ⟨w₂.1, by omega⟩ := hu₂
      exact hne (Fin.ext (by simpa using congr_arg Fin.val (h1.symm.trans h2)))
    · intro w
      haveI : Nonempty (φ w) := ⟨⟨⟨w.1, by omega⟩, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      have : x = y := Subtype.ext (x.2.trans y.2.symm)
      rw [this]
    · intro w₁ w₂ hne
      refine ⟨⟨w₁.1, by omega⟩, rfl, ⟨w₂.1, by omega⟩, rfl, ?_, rfl⟩
      intro heq
      exact hne (Fin.ext (by simpa using congr_arg Fin.val heq))

end OMA.S_mo_250179.Proof

theorem OMA.solution : type_of% @OMA.S_mo_250179.main :=
  ⟨OMA.S_mo_250179.Proof.part1,
   OMA.S_mo_250179.Proof.part2,
   OMA.S_mo_250179.Proof.part3,
   OMA.S_mo_250179.Proof.part4,
   OMA.S_mo_250179.Proof.part5⟩
