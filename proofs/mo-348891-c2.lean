import OMAStatements.S_mo_348891_c2

/-!
# Proof of `OMA.S_mo_348891_c2.main`

Credit: `@pankajarm` (corrected edition and proofs of Q2(a) for trees and paths and Q2(b) for dense
and sparse Erdos-Renyi random graphs); adapts `part1` from `proofs/mo-348891.lean` on main
(first solved by `@DanielZagaynov`, PR #178789; shortened on main by `@mr-lock`, PR #185694,
commit `88d1a683dfc4`).
-/

namespace OMA.Mo348891C2

open SimpleGraph OMA.S_mo_348891_c2 Classical

section Helpers

private lemma dist_triangle_of_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v w
  calc G.dist u w ≤ (p.append q).length := SimpleGraph.dist_le (p.append q)
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = G.dist u v + G.dist v w := by rw [hp, hq]

private lemma dist_eq_zero_iff_of_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) : G.dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    rw [h] at hp
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact SimpleGraph.dist_self

private lemma iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  have hH : H.Connected := (e.connected_iff).mp hG
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    calc H.dist (e u) (e v) ≤ (p.map e.toHom).length := SimpleGraph.dist_le _
      _ = p.length := SimpleGraph.Walk.length_map _ _
      _ = G.dist u v := hp
  · obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist (e u) (e v)
    let hq' := q.map e.symm.toHom
    have hlen : hq'.length = H.dist (e u) (e v) := by
      rw [SimpleGraph.Walk.length_map, hq]
    have hsrc : e.symm (e u) = u := e.symm_apply_apply u
    have hdst : e.symm (e v) = v := e.symm_apply_apply v
    have hd : G.dist (e.symm (e u)) (e.symm (e v)) ≤ hq'.length := SimpleGraph.dist_le hq'
    rw [hsrc, hdst, hlen] at hd
    exact hd

private lemma dist_eq_two_iff {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    G.dist u v = 2 ↔ u ≠ v ∧ ¬ G.Adj u v ∧ ∃ w : V, G.Adj u w ∧ G.Adj w v := by
  constructor
  · intro h
    have hne : u ≠ v := by
      intro heq; subst heq; simp at h
    have hnadj : ¬ G.Adj u v := by
      intro hadj; have := SimpleGraph.dist_eq_one_iff_adj.mpr hadj; omega
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    rw [h] at hp
    cases p with
    | nil => simp at hp
    | cons h1 q =>
      cases q with
      | nil => simp at hp
      | cons h2 r =>
        cases r with
        | nil => exact ⟨hne, hnadj, _, h1, h2⟩
        | cons _ _ => simp at hp
  · rintro ⟨hne, hnadj, w, h1, h2⟩
    have hle : G.dist u v ≤ 2 := by
      let p : G.Walk u v := Walk.cons h1 (Walk.cons h2 Walk.nil)
      exact (SimpleGraph.dist_le p).trans_eq rfl
    have h0 : G.dist u v ≠ 0 := by
      intro h0; exact hne ((dist_eq_zero_iff_of_connected hG u v).mp h0)
    have h1' : G.dist u v ≠ 1 := by
      intro h1'; exact hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h1')
    omega

end Helpers

section Part1

private lemma part1 :
    (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (queried : Finset (Fin n)),
      G.Connected → H.Connected → n - 1 ≤ queried.card →
      AgreeOnRows G H queried → G = H) ∧
    (∀ (n : ℕ) (queried : Finset (Fin n)), 3 ≤ n → queried.card ≤ n - 2 →
      ∃ H : SimpleGraph (Fin n), H.Connected ∧ H ≠ ⊤ ∧ AgreeOnRows ⊤ H queried) := by
  refine ⟨fun n G H queried _ _ hcard hagree => ?_, fun n queried hn hcard => ?_⟩
  · ext u v
    by_cases hu : u ∈ queried
    · rw [← dist_eq_one_iff_adj, ← dist_eq_one_iff_adj, hagree u hu v]
    by_cases hv : v ∈ queried
    · rw [G.adj_comm, H.adj_comm, ← dist_eq_one_iff_adj, ← dist_eq_one_iff_adj, hagree v hv u]
    have hc : (Finset.univ \ queried).card ≤ 1 := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin]; omega
    have huv : u = v := Finset.card_le_one.mp hc u (by simp [hu]) v (by simp [hv])
    subst huv
    simp
  · have hc : 1 < (Finset.univ \ queried).card := by
      rw [Finset.card_univ_sdiff, Fintype.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    rw [Finset.mem_sdiff] at ha hb
    let H : SimpleGraph (Fin n) :=
      SimpleGraph.fromRel fun x y => ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)
    have hadj : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a) := by
      intro x y
      simp only [H, SimpleGraph.fromRel_adj]
      tauto
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
      have : 0 < (Finset.univ \ {a, b} : Finset (Fin n)).card := by
        rw [Finset.card_univ_sdiff, Fintype.card_fin, Finset.card_pair hab]; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp this
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hc
      exact ⟨c, hc.1, hc.2⟩
    have _ : Nonempty (Fin n) := ⟨a⟩
    refine ⟨H, SimpleGraph.Connected.mk (fun x y => ?_), ?_, ?_⟩
    · by_cases hxy : x = y
      · rw [hxy]
      by_cases h : H.Adj x y
      · exact h.reachable
      · rw [hadj] at h
        have hcases : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by tauto
        have hxc : H.Adj x c := by
          rw [hadj]
          refine ⟨fun h' => ?_, fun h' => hcb h'.2, fun h' => hca h'.2⟩
          rcases hcases with ⟨hx, -⟩ | ⟨hx, -⟩
          · exact hca (h'.symm.trans hx)
          · exact hcb (h'.symm.trans hx)
        have hcy : H.Adj c y := by
          rw [hadj]
          refine ⟨fun h' => ?_, fun h' => hca h'.1, fun h' => hcb h'.1⟩
          rcases hcases with ⟨-, hy⟩ | ⟨-, hy⟩
          · exact hcb (h'.trans hy)
          · exact hca (h'.trans hy)
        exact hxc.reachable.trans hcy.reachable
    · intro htop
      have : H.Adj a b := by rw [htop]; exact hab
      exact ((hadj a b).mp this).2.1 ⟨rfl, rfl⟩
    · intro u hu v
      by_cases huv : u = v
      · subst huv; simp
      · rw [dist_top_of_ne huv, eq_comm, dist_eq_one_iff_adj, hadj]
        refine ⟨huv, ?_, ?_⟩
        · rintro ⟨rfl, -⟩; exact ha.2 hu
        · rintro ⟨rfl, -⟩; exact hb.2 hu

end Part1

section Part2

private lemma isTree_of_parent {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : ∀ v : Fin n, v.1 ≠ 0 → (p v).1 < v.1) :
    (SimpleGraph.fromRel fun x y : Fin n => x.1 ≠ 0 ∧ p x = y).IsTree := by
  let G := SimpleGraph.fromRel fun x y : Fin n => x.1 ≠ 0 ∧ p x = y
  have hadj : ∀ x y : Fin n, G.Adj x y ↔ (x.1 ≠ 0 ∧ p x = y) ∨ (y.1 ≠ 0 ∧ p y = x) := by
    intro x y
    simp only [G, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      rcases h with ⟨h0, heq⟩ | ⟨h0, heq⟩
      · exact (hp x h0).ne (congrArg Fin.val heq)
      · exact (hp x h0).ne (congrArg Fin.val heq)
  have hreach0 : ∀ v : Fin n, G.Reachable v ⟨0, hn⟩ := by
    intro v
    have haux : ∀ k : ℕ, ∀ w : Fin n, w.1 = k → G.Reachable w ⟨0, hn⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro w hw
        by_cases h0 : w.1 = 0
        · have : w = ⟨0, hn⟩ := Fin.ext h0
          rw [this]
        · have hlt : (p w).1 < k := by rw [← hw]; exact hp w h0
          have hadj_wp : G.Adj w (p w) := (hadj w (p w)).mpr (Or.inl ⟨h0, rfl⟩)
          exact hadj_wp.reachable.trans (ih (p w).1 hlt (p w) rfl)
    exact haux v.1 v rfl
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v =>
    (hreach0 u).trans (hreach0 v).symm
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  let f : {v : Fin n // v.1 ≠ 0} → G.edgeSet := fun v =>
    ⟨s(v.1, p v.1), by
      rw [SimpleGraph.mem_edgeSet]
      exact (hadj v.1 (p v.1)).mpr (Or.inl ⟨v.2, rfl⟩)⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro v₁ v₂ h
      have hs : s(v₁.1, p v₁.1) = s(v₂.1, p v₂.1) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have hlt1 := hp v₁.1 v₁.2
        have hlt2 := hp v₂.1 v₂.2
        have h1' := congrArg Fin.val h1
        have h2' := congrArg Fin.val h2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet, hadj] at he
        rcases he with ⟨hx, hpx⟩ | ⟨hy, hpy⟩
        · refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
          simp [f, hpx]
        · refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
          simp [f, hpy, Sym2.eq_swap]
  have hcard_edge : Fintype.card G.edgeSet = Fintype.card {v : Fin n // v.1 ≠ 0} :=
    (Fintype.card_of_bijective hf_bij).symm
  have hcard_nz : Fintype.card {v : Fin n // v.1 ≠ 0} + 1 = n := by
    have hc : Fintype.card {v : Fin n // v.1 ≠ 0} = n - 1 := by
      have h1 := Fintype.card_subtype_compl (fun v : Fin n => v.1 = 0)
      have hzero : Fintype.card {v : Fin n // v.1 = 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨⟨0, hn⟩, rfl⟩, fun x => Subtype.ext (Fin.ext x.2)⟩
      rw [Fintype.card_fin, hzero] at h1
      exact h1
    omega
  rw [hcard_edge]
  exact hcard_nz

private def starClawParent (n : ℕ) (hn : 0 < n) (v : Fin n) : Fin n :=
  let m := (n - 1) / 3
  if h : 1 ≤ v.1 ∧ v.1 ≤ 3 * m ∧ (v.1 - 1) % 3 = 2 then
    ⟨v.1 - 2, by omega⟩
  else
    ⟨0, hn⟩

private lemma starClawParent_lt (n : ℕ) (hn : 0 < n) (v : Fin n) (hv : v.1 ≠ 0) :
    (starClawParent n hn v).1 < v.1 := by
  dsimp only [starClawParent]
  split_ifs with h
  · dsimp; omega
  · dsimp; omega

private lemma part2 :
    ∀ n : ℕ, 4 ≤ n →
      ∃ T : SimpleGraph (Fin n), T.IsTree ∧
        ∀ queried : Finset (Fin n), queried.card < (n - 1) / 3 →
          ∃ T' : SimpleGraph (Fin n), T'.IsTree ∧ T' ≠ T ∧ AgreeOnRows T T' queried := by
  intro n hn4
  have hn : 0 < n := by omega
  let m := (n - 1) / 3
  let p := starClawParent n hn
  let T : SimpleGraph (Fin n) := SimpleGraph.fromRel fun x y => x.1 ≠ 0 ∧ p x = y
  have hT_tree : T.IsTree := isTree_of_parent hn p (starClawParent_lt n hn)
  have hT_conn : T.Connected := hT_tree.connected
  have hadj : ∀ x y : Fin n, T.Adj x y ↔ (x.1 ≠ 0 ∧ p x = y) ∨ (y.1 ≠ 0 ∧ p y = x) := by
    intro x y
    simp only [T, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      rcases h with ⟨h0, heq⟩ | ⟨h0, heq⟩
      · exact (starClawParent_lt n hn x h0).ne (congrArg Fin.val heq)
      · exact (starClawParent_lt n hn x h0).ne (congrArg Fin.val heq)
  refine ⟨T, hT_tree, fun queried hq => ?_⟩
  let uOf : Fin m → Fin n := fun i => ⟨3 * i.1 + 1, by have := i.2; omega⟩
  let wOf : Fin m → Fin n := fun i => ⟨3 * i.1 + 2, by have := i.2; omega⟩
  let tOf : Fin m → Fin n := fun i => ⟨3 * i.1 + 3, by have := i.2; omega⟩
  let block : Fin m → Finset (Fin n) := fun i => {uOf i, wOf i, tOf i}
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) block := by
    intro i _ j _ hij
    change Disjoint (block i) (block j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [block, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    have hneq : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases hxi with rfl | rfl | rfl <;> rcases hxj with h | h | h <;>
      have hval := congrArg Fin.val h <;> dsimp [uOf, wOf, tOf] at hval <;> omega
  have hex : ∃ i : Fin m, Disjoint (block i) queried := by
    by_contra hall
    push Not at hall
    have hhit : ∀ i : Fin m, 1 ≤ (block i ∩ queried).card := by
      intro i
      have hnd := hall i
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hx1, hx2⟩ := hnd
      exact Finset.one_le_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
    have hle : m ≤ queried.card := by
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, (block i ∩ queried).card := Finset.sum_le_sum fun i _ => hhit i
        _ = (Finset.univ.biUnion fun i : Fin m => block i ∩ queried).card := by
              rw [Finset.card_biUnion]
              intro i _ j _ hij
              exact (hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij).mono
                Finset.inter_subset_left Finset.inter_subset_left
        _ ≤ queried.card := Finset.card_le_card (by
              intro x hx
              rw [Finset.mem_biUnion] at hx
              obtain ⟨_, _, hx'⟩ := hx
              exact (Finset.mem_inter.mp hx').2)
    omega
  obtain ⟨i, hi_disj⟩ := hex
  let u := uOf i
  let w := wOf i
  let t := tOf i
  let r0 : Fin n := ⟨0, hn⟩
  have hu_not : u ∉ queried := Finset.disjoint_left.mp hi_disj (by simp [block, u])
  have hw_not : w ∉ queried := Finset.disjoint_left.mp hi_disj (by simp [block, w])
  have ht_not : t ∉ queried := Finset.disjoint_left.mp hi_disj (by simp [block, t])
  have hpu : p u = r0 := by
    apply Fin.ext
    dsimp [p, starClawParent, u, uOf, r0]
    split_ifs with h
    · omega
    · rfl
  have hpw : p w = r0 := by
    apply Fin.ext
    dsimp [p, starClawParent, w, wOf, r0]
    split_ifs with h
    · omega
    · rfl
  have hpt : p t = u := by
    apply Fin.ext
    dsimp [p, starClawParent, t, tOf, u, uOf]
    have hi2 := i.2
    split_ifs with h
    · dsimp; omega
    · exfalso; exact h ⟨by omega, by omega, by omega⟩
  have hnu : ∀ z : Fin n, T.Adj u z → z = r0 ∨ z = t := by
    intro z h
    rw [hadj] at h
    rcases h with ⟨_, hEq⟩ | ⟨hz0, hEq⟩
    · left; rw [← hEq, hpu]
    · right
      dsimp only [p, starClawParent] at hEq
      split_ifs at hEq with hc
      · have hval := congrArg Fin.val hEq
        dsimp [u, uOf] at hval
        exact Fin.ext (by dsimp [t, tOf]; omega)
      · have hval := congrArg Fin.val hEq
        dsimp [u, uOf] at hval
        omega
  have hnw : ∀ z : Fin n, T.Adj w z → z = r0 := by
    intro z h
    rw [hadj] at h
    rcases h with ⟨_, hEq⟩ | ⟨hz0, hEq⟩
    · rw [← hEq, hpw]
    · dsimp only [p, starClawParent] at hEq
      split_ifs at hEq with hc
      · have hval := congrArg Fin.val hEq
        dsimp [w, wOf] at hval
        omega
      · have hval := congrArg Fin.val hEq
        dsimp [w, wOf] at hval
        omega
  have hnt : ∀ z : Fin n, T.Adj t z → z = u := by
    intro z h
    rw [hadj] at h
    rcases h with ⟨_, hEq⟩ | ⟨hz0, hEq⟩
    · rw [← hEq, hpt]
    · dsimp only [p, starClawParent] at hEq
      split_ifs at hEq with hc
      · have hval := congrArg Fin.val hEq
        dsimp [t, tOf] at hval
        omega
      · have hval := congrArg Fin.val hEq
        dsimp [t, tOf] at hval
        omega
  have hadj_r0_u : T.Adj r0 u := (hadj r0 u).mpr (Or.inr ⟨by dsimp [u, uOf]; omega, hpu⟩)
  have hadj_r0_w : T.Adj r0 w := (hadj r0 w).mpr (Or.inr ⟨by dsimp [w, wOf]; omega, hpw⟩)
  have hadj_u_t : T.Adj u t := (hadj u t).mpr (Or.inr ⟨by dsimp [t, tOf]; omega, hpt⟩)
  have hdist_u : ∀ x : Fin n, x ≠ u → x ≠ t → T.dist x u = T.dist x r0 + 1 := by
    intro x hxu hxt
    apply le_antisymm
    · calc T.dist x u ≤ T.dist x r0 + T.dist r0 u := dist_triangle_of_connected hT_conn x r0 u
        _ = T.dist x r0 + 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_r0_u]
    · obtain ⟨q, hq⟩ := hT_conn.exists_walk_length_eq_dist u x
      cases q with
      | nil => exact absurd rfl hxu
      | @cons _ z _ h1 q1 =>
        rcases hnu z h1 with rfl | rfl
        · have hle : T.dist r0 x ≤ q1.length := SimpleGraph.dist_le q1
          rw [SimpleGraph.dist_comm (u := x) (v := u), SimpleGraph.dist_comm (u := x) (v := r0), ← hq]
          simp only [Walk.length_cons]
          omega
        · cases q1 with
          | nil => exact absurd rfl hxt
          | @cons _ z2 _ h2 q2 =>
            have hz2 : z2 = u := hnt z2 h2
            subst hz2
            have hle : T.dist u x ≤ q2.length := SimpleGraph.dist_le q2
            simp only [Walk.length_cons] at hq
            omega
  have hdist_w : ∀ x : Fin n, x ≠ w → T.dist x w = T.dist x r0 + 1 := by
    intro x hxw
    apply le_antisymm
    · calc T.dist x w ≤ T.dist x r0 + T.dist r0 w := dist_triangle_of_connected hT_conn x r0 w
        _ = T.dist x r0 + 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_r0_w]
    · obtain ⟨q, hq⟩ := hT_conn.exists_walk_length_eq_dist w x
      cases q with
      | nil => exact absurd rfl hxw
      | @cons _ z _ h1 q1 =>
        have hz : z = r0 := hnw z h1
        subst hz
        have hle : T.dist r0 x ≤ q1.length := SimpleGraph.dist_le q1
        rw [SimpleGraph.dist_comm (u := x) (v := w), SimpleGraph.dist_comm (u := x) (v := r0), ← hq]
        simp only [Walk.length_cons]
        omega
  let φ : Equiv.Perm (Fin n) := Equiv.swap u w
  let T' : SimpleGraph (Fin n) := SimpleGraph.comap φ T
  let eIso : T' ≃g T :=
    { toEquiv := φ
      map_rel_iff' := by intro a b; rfl }
  have hT'_tree : T'.IsTree := by
    refine ⟨(eIso.connected_iff).mpr hT_conn, (eIso.isAcyclic_iff).mpr hT_tree.isAcyclic⟩
  have hT'_ne : T' ≠ T := by
    intro heq
    have h1 : T'.Adj u t := by rw [heq]; exact hadj_u_t
    have h2 : T.Adj (φ u) (φ t) := h1
    have hφu : φ u = w := Equiv.swap_apply_left u w
    have htu : t ≠ u := fun h => by have := congrArg Fin.val h; dsimp [t, tOf, u, uOf] at this; omega
    have htw : t ≠ w := fun h => by have := congrArg Fin.val h; dsimp [t, tOf, w, wOf] at this; omega
    have hφt : φ t = t := Equiv.swap_apply_of_ne_of_ne htu htw
    rw [hφu, hφt] at h2
    have htr0 := hnw t h2
    have := congrArg Fin.val htr0
    dsimp [t, tOf, r0] at this
    omega
  refine ⟨T', hT'_tree, hT'_ne, fun x hx y => ?_⟩
  have hxu : x ≠ u := fun h => hu_not (h ▸ hx)
  have hxw : x ≠ w := fun h => hw_not (h ▸ hx)
  have hxt : x ≠ t := fun h => ht_not (h ▸ hx)
  have hφx : φ x = x := Equiv.swap_apply_of_ne_of_ne hxu hxw
  have hdist_eq : T'.dist x y = T.dist x (φ y) := by
    have := iso_dist_eq eIso.symm hT_conn (φ x) (φ y)
    have h1 : eIso.symm (φ x) = x := Equiv.symm_apply_apply φ x
    have h2 : eIso.symm (φ y) = y := Equiv.symm_apply_apply φ y
    rw [h1, h2, hφx] at this
    exact this
  rw [hdist_eq]
  by_cases hyu : y = u
  · subst hyu
    rw [Equiv.swap_apply_left, hdist_u x hxu hxt, hdist_w x hxw]
  by_cases hyw : y = w
  · subst hyw
    rw [Equiv.swap_apply_right, hdist_w x hxw, hdist_u x hxu hxt]
  · rw [Equiv.swap_apply_of_ne_of_ne hyu hyw]

end Part2

section Part3

private lemma path_dist_eq {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (he : ∀ u v : Fin n, G.Adj u v ↔ (e u).1 + 1 = (e v).1 ∨ (e v).1 + 1 = (e u).1) :
    ∀ u v : Fin n, G.dist u v = Nat.dist (e u).1 (e v).1 := by
  have hwalk_ge : ∀ {u v : Fin n} (p : G.Walk u v), Nat.dist (e u).1 (e v).1 ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c h q ih =>
      have hab := (he a b).mp h
      simp only [Walk.length_cons, Nat.dist] at ih ⊢
      omega
  have hwalk_le : ∀ (d : ℕ) (u v : Fin n), (e u).1 + d = (e v).1 →
      ∃ p : G.Walk u v, p.length = d := by
    intro d
    induction d with
    | zero =>
      intro u v h
      have huv : u = v := e.injective (Fin.ext (by omega))
      subst huv
      exact ⟨Walk.nil, rfl⟩
    | succ d ih =>
      intro u v h
      have hlt : (e u).1 + 1 < n := by have := (e v).2; omega
      let w : Fin n := e.symm ⟨(e u).1 + 1, hlt⟩
      have hew : (e w).1 = (e u).1 + 1 := by simp [w]
      have hadj : G.Adj u w := (he u w).mpr (Or.inl hew.symm)
      obtain ⟨q, hq⟩ := ih w v (by omega)
      exact ⟨Walk.cons hadj q, by simp [hq]⟩
  intro u v
  have hex : ∃ p : G.Walk u v, p.length = Nat.dist (e u).1 (e v).1 := by
    by_cases h : (e u).1 ≤ (e v).1
    · obtain ⟨p, hp⟩ := hwalk_le ((e v).1 - (e u).1) u v (by omega)
      exact ⟨p, by rw [hp, Nat.dist]; omega⟩
    · obtain ⟨p, hp⟩ := hwalk_le ((e u).1 - (e v).1) v u (by omega)
      exact ⟨p.reverse, by rw [Walk.length_reverse, hp, Nat.dist]; omega⟩
  obtain ⟨p, hp⟩ := hex
  have hreach : G.Reachable u v := ⟨p⟩
  apply le_antisymm
  · exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
    rw [← hq]
    exact hwalk_ge q

private lemma part3 :
    ∀ (n : ℕ) (hn : 1 ≤ n) (G : SimpleGraph (Fin n)), IsPathGraph G →
      ∀ v₂ : Fin n, (∀ w : Fin n, G.dist ⟨0, hn⟩ w ≤ G.dist ⟨0, hn⟩ v₂) →
        ∀ H : SimpleGraph (Fin n), H.Connected →
          AgreeOnRows G H ({⟨0, hn⟩, v₂} : Finset (Fin n)) → G = H := by
  intro n hn G ⟨e, he⟩ v₂ hmax H hH hagree
  have hdistG := path_dist_eq G e he
  let v₁ : Fin n := ⟨0, hn⟩
  have h0_le := hmax (e.symm ⟨0, hn⟩)
  have h1_le := hmax (e.symm ⟨n - 1, by omega⟩)
  rw [hdistG, hdistG] at h0_le h1_le
  simp only [Equiv.apply_symm_apply] at h0_le h1_le
  have hend : (e v₂).1 = 0 ∨ (e v₂).1 = n - 1 := by
    have hv1 : (e v₁).1 < n := (e v₁).2
    have hv2 : (e v₂).1 < n := (e v₂).2
    simp only [Nat.dist] at h0_le h1_le
    omega
  have hd_inj : Function.Injective (fun w : Fin n => G.dist v₂ w) := by
    intro a b hab
    dsimp only at hab
    rw [hdistG, hdistG] at hab
    have ha := (e a).2
    have hb := (e b).2
    rcases hend with h0 | h1
    · simp only [h0, Nat.dist] at hab
      exact e.injective (Fin.ext (by omega))
    · simp only [h1, Nat.dist] at hab
      exact e.injective (Fin.ext (by omega))
  have hd_adj : ∀ u v : Fin n,
      G.Adj u v ↔ G.dist v₂ u + 1 = G.dist v₂ v ∨ G.dist v₂ v + 1 = G.dist v₂ u := by
    intro u v
    rw [he u v, hdistG, hdistG]
    have hu := (e u).2
    have hv := (e v).2
    rcases hend with h0 | h1
    · simp only [h0, Nat.dist]; omega
    · simp only [h1, Nat.dist]; omega
  have hrow : ∀ w : Fin n, H.dist v₂ w = G.dist v₂ w := fun w =>
    (hagree v₂ (by simp) w).symm
  ext u v
  constructor
  · intro huv
    rw [hd_adj] at huv
    suffices hdir : ∀ a b : Fin n, G.dist v₂ a + 1 = G.dist v₂ b → H.Adj a b by
      rcases huv with h | h
      · exact hdir u v h
      · exact (hdir v u h).symm
    intro a b hab
    obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist b v₂
    have hlen : p.length = G.dist v₂ b := by
      rw [hp, SimpleGraph.dist_comm, hrow b]
    cases p with
    | nil =>
      simp only [Walk.length_nil] at hlen
      omega
    | @cons _ w _ hbw q =>
      have hdw_le : G.dist v₂ w ≤ G.dist v₂ a := by
        have hq : H.dist w v₂ ≤ q.length := SimpleGraph.dist_le q
        rw [SimpleGraph.dist_comm, hrow w] at hq
        simp only [Walk.length_cons] at hlen
        omega
      have hdb_le : G.dist v₂ b ≤ G.dist v₂ w + 1 := by
        have := dist_triangle_of_connected hH v₂ w b
        rw [hrow b, hrow w, SimpleGraph.dist_eq_one_iff_adj.mpr hbw.symm] at this
        exact this
      have hdw_eq : G.dist v₂ w = G.dist v₂ a := by omega
      have hwa : w = a := hd_inj hdw_eq
      subst hwa
      exact hbw.symm
  · intro huv
    rw [hd_adj]
    have hne : u ≠ v := huv.ne
    have hdn : G.dist v₂ u ≠ G.dist v₂ v := fun h => hne (hd_inj h)
    have h1 : G.dist v₂ v ≤ G.dist v₂ u + 1 := by
      have := dist_triangle_of_connected hH v₂ u v
      rw [hrow u, hrow v, SimpleGraph.dist_eq_one_iff_adj.mpr huv] at this
      exact this
    have h2 : G.dist v₂ u ≤ G.dist v₂ v + 1 := by
      have := dist_triangle_of_connected hH v₂ v u
      rw [hrow u, hrow v, SimpleGraph.dist_eq_one_iff_adj.mpr huv.symm] at this
      exact this
    omega

end Part3

section ERMeasure

private abbrev EdgeType (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private def mkEdge {n : ℕ} {a b : Fin n} (hab : a ≠ b) : EdgeType n :=
  ⟨s(a, b), by rw [Sym2.mk_isDiag_iff]; exact hab⟩

private noncomputable def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (EdgeType n → Bool) where
  toFun G e := decide (e.1 ∈ G.edgeSet)
  invFun f := SimpleGraph.fromEdgeSet {e : Sym2 (Fin n) | ∃ h : ¬ e.IsDiag, f ⟨e, h⟩ = true}
  left_inv G := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff,
        SimpleGraph.mem_edgeSet, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_, h⟩, _⟩; exact h
      · intro h; exact ⟨⟨huv, h⟩, huv⟩
  right_inv f := by
    funext ⟨e, he⟩
    have hnd : e ∉ Sym2.diagSet := he
    simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq, hnd,
      not_false_eq_true, and_true]
    cases hf : f ⟨e, he⟩ <;> simp [hf, he]

private lemma card_edgeType (n : ℕ) : Fintype.card (EdgeType n) = n.choose 2 := by
  have hdiag : Fintype.card {e : Sym2 (Fin n) // e.IsDiag} = n := by
    let f : Fin n → {e : Sym2 (Fin n) // e.IsDiag} :=
      fun v => ⟨s(v, v), Sym2.mk_isDiag_iff.mpr rfl⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro a b h
        have hs : s(a, a) = s(b, b) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a = b := Sym2.mk_isDiag_iff.mp he
          subst hab
          exact ⟨a, rfl⟩
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  have hsum : Fintype.card (EdgeType n) = (n + 1).choose 2 - n := by
    have h1 := Fintype.card_subtype_compl (fun e : Sym2 (Fin n) => e.IsDiag)
    rw [Sym2.card, Fintype.card_fin, hdiag] at h1
    exact h1
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  rw [hsum, hch]
  omega

private lemma card_edgeFinset_eq_filter {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card = (Finset.univ.filter fun e : EdgeType n => graphEquiv n G e = true).card := by
  refine Finset.card_bij
    (fun e he => (⟨e, G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)⟩ : EdgeType n))
    (fun e he => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphEquiv, Equiv.coe_fn_mk,
        decide_eq_true_eq]
      exact SimpleGraph.mem_edgeFinset.mp he)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun e he => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphEquiv, Equiv.coe_fn_mk,
        decide_eq_true_eq] at he
      exact ⟨e.1, SimpleGraph.mem_edgeFinset.mpr he, Subtype.ext rfl⟩)

private lemma erProb_eq_prod (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) :
    erProb n p G = ∏ e : EdgeType n, if graphEquiv n G e = true then p else 1 - p := by
  dsimp only [erProb]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have htrue : (Finset.univ.filter fun e : EdgeType n => graphEquiv n G e = true).card =
      G.edgeFinset.card := (card_edgeFinset_eq_filter G).symm
  have hfalse : (Finset.univ.filter fun e : EdgeType n => ¬ graphEquiv n G e = true).card =
      n.choose 2 - G.edgeFinset.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (EdgeType n)))
      (p := fun e : EdgeType n => graphEquiv n G e = true)
    rw [Finset.card_univ, card_edgeType, htrue] at hadd
    omega
  rw [htrue, hfalse]

private lemma erProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (G : SimpleGraph (Fin n)) : 0 ≤ erProb n p G := by
  rw [erProb_eq_prod]
  refine Finset.prod_nonneg fun e _ => ?_
  split_ifs <;> linarith

private lemma sum_prod_bool (n : ℕ) (f : EdgeType n → Bool → ℝ) :
    ∑ G : SimpleGraph (Fin n), ∏ e : EdgeType n, f e (graphEquiv n G e) =
      ∏ e : EdgeType n, (f e true + f e false) := by
  rw [Fintype.sum_equiv (graphEquiv n) _ (fun x => ∏ e : EdgeType n, f e (x e)) (fun _ => rfl)]
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]

private lemma sum_erProb_eq_one (n : ℕ) (p : ℝ) :
    ∑ G : SimpleGraph (Fin n), erProb n p G = 1 := by
  simp_rw [erProb_eq_prod]
  rw [sum_prod_bool n (fun _ b => if b = true then p else 1 - p)]
  simp

private lemma erProbSet_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : SimpleGraph (Fin n) → Prop) : 0 ≤ erProbSet n p P := by
  dsimp only [erProbSet]
  refine Finset.sum_nonneg fun G _ => ?_
  split_ifs
  · exact erProb_nonneg n hp0 hp1 G
  · exact le_rfl

private lemma erProbSet_le_one (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : SimpleGraph (Fin n) → Prop) : erProbSet n p P ≤ 1 := by
  rw [← sum_erProb_eq_one n p]
  dsimp only [erProbSet]
  refine Finset.sum_le_sum fun G _ => ?_
  split_ifs
  · exact le_rfl
  · exact erProb_nonneg n hp0 hp1 G

private lemma erProbSet_compl (n : ℕ) (p : ℝ) (P : SimpleGraph (Fin n) → Prop) :
    erProbSet n p P + erProbSet n p (fun G => ¬ P G) = 1 := by
  dsimp only [erProbSet]
  rw [← Finset.sum_add_distrib, ← sum_erProb_eq_one n p]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases h : P G <;> simp [h]

private lemma erProbSet_mono (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {P Q : SimpleGraph (Fin n) → Prop} (h : ∀ G, P G → Q G) :
    erProbSet n p P ≤ erProbSet n p Q := by
  dsimp only [erProbSet]
  refine Finset.sum_le_sum fun G _ => ?_
  by_cases hP : P G
  · simp [hP, h G hP]
  · simp only [hP, ↓reduceIte]
    split_ifs
    · exact erProb_nonneg n hp0 hp1 G
    · exact le_rfl

private lemma erProbSet_union_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P Q : SimpleGraph (Fin n) → Prop) :
    erProbSet n p (fun G => P G ∨ Q G) ≤ erProbSet n p P + erProbSet n p Q := by
  dsimp only [erProbSet]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun G _ => ?_
  have hnn := erProb_nonneg n hp0 hp1 G
  by_cases hP : P G <;> by_cases hQ : Q G <;>
    simp only [hP, hQ, or_true, or_false, ↓reduceIte] <;> linarith

private lemma erProbSet_biUnion_le {ι : Type*} (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ι) (P : ι → SimpleGraph (Fin n) → Prop) :
    erProbSet n p (fun G => ∃ i ∈ s, P i G) ≤ ∑ i ∈ s, erProbSet n p (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [erProbSet]
  | @insert a s ha ih =>
    have h1 : erProbSet n p (fun G => ∃ i ∈ insert a s, P i G) =
        erProbSet n p (fun G => P a G ∨ ∃ i ∈ s, P i G) := by
      congr 1; funext G; simp
    rw [h1, Finset.sum_insert ha]
    exact (erProbSet_union_le n hp0 hp1 _ _).trans (add_le_add le_rfl ih)

private noncomputable def blockProb {n : ℕ} (p : ℝ) (S : Finset (EdgeType n))
    (E : (S → Bool) → Prop) : ℝ :=
  ∑ x : S → Bool, if E x then ∏ e : S, (if x e = true then p else 1 - p) else 0

private lemma erProbSet_blocks {ι : Type*} (n : ℕ) (p : ℝ) (I : Finset ι)
    (B : ι → Finset (EdgeType n))
    (hdisj : Set.PairwiseDisjoint (I : Set ι) B)
    (E : ∀ i : ι, (B i → Bool) → Prop) :
    erProbSet n p (fun G => ∀ i ∈ I, E i (fun e => graphEquiv n G e.1)) =
      ∏ i ∈ I, blockProb p (B i) (E i) := by
  let U : Finset (EdgeType n) := I.biUnion B
  let w : Bool → ℝ := fun b => if b = true then p else 1 - p
  have hmemU : ∀ e : EdgeType n, e ∈ U ↔ ∃ i : I, e ∈ B i.1 := by
    intro e; simp [U]
  have huniq : ∀ {e : EdgeType n} {i j : I}, e ∈ B i.1 → e ∈ B j.1 → i = j := by
    intro e i j hi hj
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
    exact Finset.disjoint_left.mp (hdisj i.2 j.2 hne') hi hj
  let eSplit : (EdgeType n → Bool) ≃
      ((i : I) → (B i.1 → Bool)) × ({e : EdgeType n // e ∉ U} → Bool) :=
    { toFun := fun f => (fun i e => f e.1, fun e => f e.1)
      invFun := fun ⟨g, h⟩ e =>
        if he : e ∈ U then
          let i := Classical.choose ((hmemU e).mp he)
          g i ⟨e, Classical.choose_spec ((hmemU e).mp he)⟩
        else
          h ⟨e, he⟩
      left_inv := fun f => by
        funext e
        by_cases he : e ∈ U <;> simp [he]
      right_inv := fun ⟨g, h⟩ => by
        refine Prod.ext ?_ ?_
        · funext i ⟨e, heB⟩
          have heU : e ∈ U := (hmemU e).mpr ⟨i, heB⟩
          simp only [heU, ↓reduceDIte]
          have hi : Classical.choose ((hmemU e).mp heU) = i :=
            huniq (Classical.choose_spec ((hmemU e).mp heU)) heB
          cases hi
          rfl
        · funext ⟨e, he⟩
          simp [he] }
  have hprod : ∀ f : EdgeType n → Bool,
      ∏ e : EdgeType n, w (f e) =
        (∏ i : I, ∏ e : B i.1, w ((eSplit f).1 i e)) *
        (∏ e : {e : EdgeType n // e ∉ U}, w ((eSplit f).2 e)) := by
    intro f
    have h1 : ∏ e : EdgeType n, w (f e) =
        (∏ e ∈ U, w (f e)) * (∏ e ∈ Uᶜ, w (f e)) := by
      rw [← Finset.prod_mul_prod_compl U]
    rw [h1]
    congr 1
    · rw [Finset.prod_biUnion hdisj]
      rw [← Finset.prod_coe_sort I]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_coe_sort (B i.1)]
      rfl
    · refine Finset.prod_bij (fun e he => (⟨e, Finset.mem_compl.mp he⟩ : {e // e ∉ U}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨e, he⟩ _ => ⟨e, Finset.mem_compl.mpr he, rfl⟩)
        (fun _ _ => rfl)
  dsimp only [erProbSet]
  simp_rw [erProb_eq_prod]
  rw [Fintype.sum_equiv (graphEquiv n) _ (fun f =>
    if ∀ i ∈ I, E i (fun e => f e.1) then ∏ e : EdgeType n, w (f e) else 0) (fun _ => rfl)]
  rw [Fintype.sum_equiv eSplit _ (fun z =>
    (if ∀ i : I, E i (z.1 i) then ∏ i : I, ∏ e : B i.1, w (z.1 i e) else 0) *
      (∏ e : {e : EdgeType n // e ∉ U}, w (z.2 e))) (fun f => by
        rw [hprod f]
        by_cases hE : ∀ i ∈ I, E i (fun e => f e.1)
        · have hE' : ∀ i : I, E i ((eSplit f).1 i) := fun i => hE i.1 i.2
          rw [if_pos hE, if_pos hE']
        · have hE' : ¬ ∀ i : I, E i ((eSplit f).1 i) := fun h => hE fun i hi => h ⟨i, hi⟩
          rw [if_neg hE, if_neg hE', zero_mul])]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ x : (i : I) → (B i.1 → Bool),
      ∑ y : {e : EdgeType n // e ∉ U} → Bool,
        (if ∀ i : I, E i ((x, y).1 i) then ∏ i : I, ∏ e : B i.1, w ((x, y).1 i e) else 0) *
          ∏ e : {e : EdgeType n // e ∉ U}, w ((x, y).2 e) =
      (if ∀ i : I, E i (x i) then ∏ i : I, ∏ e : B i.1, w (x i e) else 0) *
        ∑ y : {e : EdgeType n // e ∉ U} → Bool, ∏ e : {e : EdgeType n // e ∉ U}, w (y e) := by
    intro x
    dsimp only
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => hsplit x, ← Finset.sum_mul]
  have hrest : ∑ x : {e : EdgeType n // e ∉ U} → Bool,
      ∏ e : {e : EdgeType n // e ∉ U}, w (x e) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun e _ => ?_
    rw [Fintype.sum_bool]
    dsimp only [w]
    rw [if_pos rfl, if_neg Bool.false_ne_true]
    ring
  rw [hrest, mul_one]
  have hterm : ∀ z : (i : I) → (B i.1 → Bool),
      (if ∀ i : I, E i (z i) then ∏ i : I, ∏ e : B i.1, w (z i e) else 0) =
        ∏ i : I, (if E i (z i) then ∏ e : B i.1, w (z i e) else 0) := by
    intro z
    by_cases h : ∀ i : I, E i (z i)
    · rw [if_pos h]
      exact Finset.prod_congr rfl fun i _ => by rw [if_pos (h i)]
    · rw [if_neg h]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
  rw [Finset.sum_congr rfl fun z _ => hterm z,
    ← Fintype.prod_sum (fun (i : I) (y : B i.1 → Bool) =>
      if E i.1 y then ∏ e : B i.1, w (y e) else 0),
    ← Finset.prod_coe_sort I]
  rfl

private lemma blockProb_all_false {n : ℕ} (p : ℝ) (S : Finset (EdgeType n)) :
    blockProb p S (fun x => ∀ e : S, x e = false) = (1 - p) ^ S.card := by
  dsimp only [blockProb]
  refine Eq.trans (b := ∑ x : S → Bool, ∏ e : S, (if x e = false then 1 - p else 0))
    (Finset.sum_congr rfl fun x _ => ?_) ?_
  · by_cases h : ∀ e : S, x e = false
    · rw [if_pos h]
      exact Finset.prod_congr rfl fun e _ => by simp [h e]
    · rw [if_neg h]
      push Not at h
      obtain ⟨e₀, he₀⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀])
  · rw [← Fintype.prod_sum (fun (_ : S) (b : Bool) => if b = false then 1 - p else 0)]
    calc ∏ _e : S, ∑ b : Bool, (if b = false then 1 - p else 0)
        = ∏ _e : S, (1 - p) := Finset.prod_congr rfl fun _ _ => by
            rw [Fintype.sum_bool, if_neg Bool.false_ne_true.symm, if_pos rfl, zero_add]
      _ = (1 - p) ^ S.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private lemma blockProb_cylinder {n : ℕ} (p : ℝ) (S : Finset (EdgeType n))
    (t : S → Bool) :
    blockProb p S (fun x => x = t) =
      ∏ e : S, (if t e = true then p else 1 - p) := by
  dsimp only [blockProb]
  rw [Finset.sum_eq_single t]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ t) h

private lemma blockProb_compl {n : ℕ} (p : ℝ) (S : Finset (EdgeType n))
    (E : (S → Bool) → Prop) :
    blockProb p S E + blockProb p S (fun x => ¬ E x) = 1 := by
  dsimp only [blockProb]
  rw [← Finset.sum_add_distrib]
  refine Eq.trans (b := ∑ x : S → Bool, ∏ e : S, (if x e = true then p else 1 - p))
    (Finset.sum_congr rfl fun x _ => ?_) ?_
  · by_cases h : E x <;> simp [h]
  · rw [← Fintype.prod_sum (fun (_ : S) (b : Bool) => if b = true then p else 1 - p)]
    refine Finset.prod_eq_one fun _ _ => ?_
    rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true]
    ring

private lemma erProbSet_no_edges {n : ℕ} (p : ℝ) (S : Finset (EdgeType n)) :
    erProbSet n p (fun G => ∀ e ∈ S, ¬ e.1 ∈ G.edgeSet) = (1 - p) ^ S.card := by
  have h := erProbSet_blocks n p ({()} : Finset Unit) (fun _ => S)
    (by intro a _ b _ hab; exact absurd (Subsingleton.elim a b) hab)
    (fun _ x => ∀ e : S, x e = false)
  have hEq : (fun G : SimpleGraph (Fin n) => ∀ e ∈ S, ¬ e.1 ∈ G.edgeSet) =
      (fun G : SimpleGraph (Fin n) => ∀ i ∈ ({()} : Finset Unit),
        ∀ e : S, graphEquiv n G e.1 = false) := by
    funext G
    apply propext
    constructor
    · intro hG _ _ ⟨e, he⟩
      simpa [graphEquiv] using hG e he
    · intro hG e he
      simpa [graphEquiv] using hG () (Finset.mem_singleton_self ()) ⟨e, he⟩
  rw [hEq, h, Finset.prod_singleton, blockProb_all_false]

end ERMeasure

section Part4

private lemma common_neighbors_suffices {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hcn : ∀ x y : Fin n, x ≠ y →
      2 ≤ (Finset.univ.filter fun w : Fin n => G.Adj x w ∧ G.Adj w y).card) :
    G.Connected ∧ ∀ queried : Finset (Fin n), queried.card ≤ n - 2 →
      ∃ H : SimpleGraph (Fin n), H.Connected ∧ H ≠ G ∧ AgreeOnRows G H queried := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hG_conn : G.Connected := SimpleGraph.Connected.mk fun x y => by
    by_cases hxy : x = y
    · rw [hxy]
    · have hpos : 0 < (Finset.univ.filter fun w : Fin n => G.Adj x w ∧ G.Adj w y).card := by
        have := hcn x y hxy; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hw.1.reachable.trans hw.2.reachable
  refine ⟨hG_conn, fun queried hq => ?_⟩
  have hc : 1 < (Finset.univ \ queried).card := by
    rw [Finset.card_univ_sdiff, Fintype.card_fin]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  rw [Finset.mem_sdiff] at ha hb
  let H : SimpleGraph (Fin n) :=
    { Adj := fun x y => if s(x, y) = s(a, b) then ¬ G.Adj x y else G.Adj x y
      symm := ⟨fun x y h => by
        rw [Sym2.eq_swap] at h
        split_ifs at h ⊢
        · exact fun h' => h h'.symm
        · exact h.symm⟩
      loopless := ⟨fun x h => by
        have hns : s(x, x) ≠ s(a, b) := by
          intro heq
          have h1 : (s(x, x) : Sym2 (Fin n)).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
          rw [heq, Sym2.mk_isDiag_iff] at h1
          exact hab h1
        rw [if_neg hns] at h
        exact G.loopless.irrefl x h⟩ }
  have hH_cn : ∀ x y : Fin n, x ≠ y → ∃ w : Fin n, H.Adj x w ∧ H.Adj w y := by
    intro x y hxy
    let S := Finset.univ.filter fun w : Fin n => G.Adj x w ∧ G.Adj w y
    have hS : 2 ≤ S.card := hcn x y hxy
    have hbad_le : (S.filter fun w => s(x, w) = s(a, b) ∨ s(w, y) = s(a, b)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hw₁ hw₂
      have hbad_cases : ∀ w, G.Adj x w → G.Adj w y →
          (s(x, w) = s(a, b) ∨ s(w, y) = s(a, b)) →
          ((x = a ∧ w = b) ∨ (x = b ∧ w = a) ∨ (y = a ∧ w = b) ∨ (y = b ∧ w = a)) := by
        intro w _ _ h
        rcases h with h | h <;> rw [Sym2.eq_iff] at h <;> tauto
      have h1 := hbad_cases w₁ hw₁.1.1 hw₁.1.2 hw₁.2
      have h2 := hbad_cases w₂ hw₂.1.1 hw₂.1.2 hw₂.2
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩
      all_goals first
        | rfl
        | exact absurd h2a hab
        | exact absurd h2a hab.symm
        | exact absurd h2a.symm hxy
        | exact absurd h2a hxy
        | exact absurd rfl hw₂.1.2.ne
        | exact absurd rfl hw₂.1.1.ne
    have hgood : 0 < (S.filter fun w => ¬ (s(x, w) = s(a, b) ∨ s(w, y) = s(a, b))).card := by
      have hadd := Finset.card_filter_add_card_filter_not (s := S)
        (p := fun w => s(x, w) = s(a, b) ∨ s(w, y) = s(a, b))
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hgood
    simp only [Finset.mem_filter, S, Finset.mem_univ, true_and, not_or] at hw
    refine ⟨w, ?_, ?_⟩
    · dsimp only [H]; simp [hw.2.1, hw.1.1]
    · dsimp only [H]; simp [hw.2.2, hw.1.2]
  have hH_conn : H.Connected := SimpleGraph.Connected.mk fun x y => by
    by_cases hxy : x = y
    · rw [hxy]
    · obtain ⟨w, h1, h2⟩ := hH_cn x y hxy
      exact h1.reachable.trans h2.reachable
  have hH_ne : H ≠ G := by
    intro heq
    have h1 : H.Adj a b ↔ G.Adj a b := by rw [heq]
    dsimp only [H] at h1
    simp at h1
  refine ⟨H, hH_conn, hH_ne, fun u hu v => ?_⟩
  by_cases huv : u = v
  · subst huv; simp
  have hua : u ≠ a := fun h => ha.2 (h ▸ hu)
  have hub : u ≠ b := fun h => hb.2 (h ▸ hu)
  have hns : s(u, v) ≠ s(a, b) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hua rfl
    · exact hub rfl
  have hadj_eq : H.Adj u v ↔ G.Adj u v := by
    dsimp only [H]; simp [hns]
  by_cases hguv : G.Adj u v
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hguv,
      SimpleGraph.dist_eq_one_iff_adj.mpr (hadj_eq.mpr hguv)]
  · have hhuv : ¬ H.Adj u v := fun h => hguv (hadj_eq.mp h)
    have hG2 : G.dist u v = 2 := by
      rw [dist_eq_two_iff hG_conn]
      have hpos : 0 < (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj w v).card := by
        have := hcn u v huv; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨huv, hguv, w, hw.1, hw.2⟩
    have hH2 : H.dist u v = 2 := by
      rw [dist_eq_two_iff hH_conn]
      exact ⟨huv, hhuv, hH_cn u v huv⟩
    rw [hG2, hH2]

private lemma erProb_lt_two_cn {n : ℕ} (hn : 3 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : Fin n} (huv : u ≠ v) :
    erProbSet n p (fun G =>
      (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj w v).card < 2) ≤
      (n : ℝ) * (1 - p ^ 2) ^ (n - 3) := by
  let W : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hW_card : W.card = n - 2 := by
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hW_ne : ∀ w ∈ W, w ≠ u ∧ w ≠ v := by
    intro w hw
    simp only [W, Finset.mem_erase, Finset.mem_univ, and_true] at hw
    exact ⟨hw.2, hw.1⟩
  let B : Fin n → Finset (EdgeType n) := fun w =>
    if h : w ≠ u ∧ w ≠ v then {mkEdge h.1, mkEdge h.2} else ∅
  have hB_eq : ∀ w (hw : w ∈ W),
      B w = {mkEdge (hW_ne w hw).1, mkEdge (hW_ne w hw).2} := fun w hw => by
    dsimp only [B]
    exact dif_pos (hW_ne w hw)
  have hB_card : ∀ w ∈ W, (B w).card = 2 := by
    intro w hw
    rw [hB_eq w hw]
    refine Finset.card_pair fun heq => ?_
    have hs : s(w, u) = s(w, v) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact huv h1
    · exact (hW_ne w hw).2 h1
  have hB_disj : Set.PairwiseDisjoint (W : Set (Fin n)) B := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (B w₁) (B w₂)
    rw [hB_eq w₁ hw₁, hB_eq w₂ hw₂, Finset.disjoint_left]
    have h1 := hW_ne w₁ hw₁
    intro e he1 he2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
    rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
      have hs := congrArg Subtype.val h <;> dsimp [mkEdge] at hs <;> rw [Sym2.eq_iff] at hs
    · rcases hs with ⟨h12, _⟩ | ⟨h12, _⟩
      · exact hne h12
      · exact h1.1 h12
    · rcases hs with ⟨h12, _⟩ | ⟨h12, _⟩
      · exact hne h12
      · exact h1.2 h12
    · rcases hs with ⟨h12, _⟩ | ⟨h12, _⟩
      · exact hne h12
      · exact h1.1 h12
    · rcases hs with ⟨h12, _⟩ | ⟨h12, _⟩
      · exact hne h12
      · exact h1.2 h12
  have hbp_cn : ∀ w ∈ W, blockProb p (B w) (fun x => ∀ e : B w, x e = true) = p ^ 2 := by
    intro w hw
    have h1 := blockProb_cylinder p (B w) (fun _ => true)
    have heq : (fun x : B w → Bool => ∀ e : B w, x e = true) = (fun x => x = fun _ => true) := by
      funext x; simp [funext_iff]
    rw [heq, h1]
    simp [hB_card w hw]
  have hbp_not_cn : ∀ w ∈ W,
      blockProb p (B w) (fun x => ¬ ∀ e : B w, x e = true) = 1 - p ^ 2 := by
    intro w hw
    have hc := blockProb_compl p (B w) (fun x => ∀ e : B w, x e = true)
    rw [hbp_cn w hw] at hc
    linarith
  have hcn_iff : ∀ (G : SimpleGraph (Fin n)) (w : Fin n) (hw : w ∈ W),
      (G.Adj u w ∧ G.Adj w v) ↔ ∀ e : B w, graphEquiv n G e.1 = true := by
    intro G w hw
    constructor
    · rintro ⟨h1, h2⟩ ⟨e, he⟩
      rw [hB_eq w hw, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simpa [graphEquiv, mkEdge] using h1.symm
      · simpa [graphEquiv, mkEdge] using h2
    · intro hall
      have hmem1 : mkEdge (hW_ne w hw).1 ∈ B w := by rw [hB_eq w hw]; simp
      have hmem2 : mkEdge (hW_ne w hw).2 ∈ B w := by rw [hB_eq w hw]; simp
      have h1 := hall ⟨mkEdge (hW_ne w hw).1, hmem1⟩
      have h2 := hall ⟨mkEdge (hW_ne w hw).2, hmem2⟩
      simp only [graphEquiv, Equiv.coe_fn_mk, mkEdge, decide_eq_true_eq,
        SimpleGraph.mem_edgeSet] at h1 h2
      exact ⟨h1.symm, h2⟩
  have hsub : ∀ G : SimpleGraph (Fin n),
      (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj w v).card < 2 →
      (∀ w ∈ W, ¬ (G.Adj u w ∧ G.Adj w v)) ∨
        ∃ w₀ ∈ W, (G.Adj u w₀ ∧ G.Adj w₀ v) ∧ ∀ w ∈ W.erase w₀, ¬ (G.Adj u w ∧ G.Adj w v) := by
    intro G hlt
    by_cases hex : ∃ w₀ ∈ W, G.Adj u w₀ ∧ G.Adj w₀ v
    · right
      obtain ⟨w₀, hw₀W, hw₀⟩ := hex
      refine ⟨w₀, hw₀W, hw₀, fun w hw hcnw => ?_⟩
      have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
      have hpair : ({w, w₀} : Finset (Fin n)) ⊆
          Finset.univ.filter fun z : Fin n => G.Adj u z ∧ G.Adj z v := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hz with rfl | rfl
        · exact hcnw
        · exact hw₀
      have h2 := Finset.card_le_card hpair
      rw [Finset.card_pair hne] at h2
      omega
    · left
      push Not at hex
      exact fun w hw ⟨h1, h2⟩ => hex w hw h1 h2
  have h0 : erProbSet n p (fun G => ∀ w ∈ W, ¬ (G.Adj u w ∧ G.Adj w v)) =
      (1 - p ^ 2) ^ (n - 2) := by
    have hEq : (fun G : SimpleGraph (Fin n) => ∀ w ∈ W, ¬ (G.Adj u w ∧ G.Adj w v)) =
        (fun G => ∀ w ∈ W, ¬ ∀ e : B w, graphEquiv n G e.1 = true) := by
      funext G
      exact propext (forall₂_congr fun w hw => not_congr (hcn_iff G w hw))
    rw [hEq, erProbSet_blocks n p W B hB_disj (fun w x => ¬ ∀ e : B w, x e = true)]
    calc ∏ w ∈ W, blockProb p (B w) (fun x => ¬ ∀ e : B w, x e = true)
        = ∏ _w ∈ W, (1 - p ^ 2) := Finset.prod_congr rfl fun w hw => hbp_not_cn w hw
      _ = (1 - p ^ 2) ^ (n - 2) := by rw [Finset.prod_const, hW_card]
  have h1 : ∀ w₀ ∈ W,
      erProbSet n p (fun G => (G.Adj u w₀ ∧ G.Adj w₀ v) ∧
          ∀ w ∈ W.erase w₀, ¬ (G.Adj u w ∧ G.Adj w v)) =
        p ^ 2 * (1 - p ^ 2) ^ (n - 3) := by
    intro w₀ hw₀
    let E1 : ∀ w : Fin n, (B w → Bool) → Prop := fun w x =>
      if w = w₀ then ∀ e : B w, x e = true else ¬ ∀ e : B w, x e = true
    have hEq : (fun G : SimpleGraph (Fin n) =>
          (G.Adj u w₀ ∧ G.Adj w₀ v) ∧ ∀ w ∈ W.erase w₀, ¬ (G.Adj u w ∧ G.Adj w v)) =
        (fun G => ∀ w ∈ W, E1 w (fun e => graphEquiv n G e.1)) := by
      funext G
      apply propext
      constructor
      · rintro ⟨hw₀G, hrest⟩ w hw
        dsimp only [E1]
        split_ifs with hww₀
        · subst hww₀; exact (hcn_iff G w hw).mp hw₀G
        · exact mt (hcn_iff G w hw).mpr (hrest w (Finset.mem_erase.mpr ⟨hww₀, hw⟩))
      · intro hall
        refine ⟨(hcn_iff G w₀ hw₀).mpr (by
          have h := hall w₀ hw₀; dsimp only [E1] at h; rwa [if_pos rfl] at h), fun w hw => ?_⟩
        have hne := (Finset.mem_erase.mp hw).1
        have hwW := (Finset.mem_erase.mp hw).2
        have h := hall w hwW
        dsimp only [E1] at h
        rw [if_neg hne] at h
        exact mt (hcn_iff G w hwW).mp h
    rw [hEq, erProbSet_blocks n p W B hB_disj E1, ← Finset.mul_prod_erase W _ hw₀]
    have hfirst : blockProb p (B w₀) (E1 w₀) = p ^ 2 := by
      have : E1 w₀ = fun x => ∀ e : B w₀, x e = true := by
        funext x; dsimp only [E1]; rw [if_pos rfl]
      rw [this, hbp_cn w₀ hw₀]
    have hsec : ∏ w ∈ W.erase w₀, blockProb p (B w) (E1 w) = (1 - p ^ 2) ^ (n - 3) := by
      calc ∏ w ∈ W.erase w₀, blockProb p (B w) (E1 w)
          = ∏ _w ∈ W.erase w₀, (1 - p ^ 2) := Finset.prod_congr rfl fun w hw => by
              have hne := (Finset.mem_erase.mp hw).1
              have hwW := (Finset.mem_erase.mp hw).2
              have : E1 w = fun x => ¬ ∀ e : B w, x e = true := by
                funext x; dsimp only [E1]; rw [if_neg hne]
              rw [this, hbp_not_cn w hwW]
        _ = (1 - p ^ 2) ^ (W.erase w₀).card := Finset.prod_const _
        _ = (1 - p ^ 2) ^ (n - 3) := by
              rw [Finset.card_erase_of_mem hw₀, hW_card, Nat.sub_sub]
    rw [hfirst, hsec]
  have hle1 := erProbSet_mono n hp0 hp1 hsub
  have hle2 := erProbSet_union_le n hp0 hp1
    (fun G => ∀ w ∈ W, ¬ (G.Adj u w ∧ G.Adj w v))
    (fun G => ∃ w₀ ∈ W, (G.Adj u w₀ ∧ G.Adj w₀ v) ∧ ∀ w ∈ W.erase w₀, ¬ (G.Adj u w ∧ G.Adj w v))
  have hle3 := erProbSet_biUnion_le n hp0 hp1 W
    (fun w₀ G => (G.Adj u w₀ ∧ G.Adj w₀ v) ∧ ∀ w ∈ W.erase w₀, ¬ (G.Adj u w ∧ G.Adj w v))
  have hsum1 : ∑ w₀ ∈ W, erProbSet n p (fun G => (G.Adj u w₀ ∧ G.Adj w₀ v) ∧
      ∀ w ∈ W.erase w₀, ¬ (G.Adj u w ∧ G.Adj w v)) =
      ((n - 2 : ℕ) : ℝ) * (p ^ 2 * (1 - p ^ 2) ^ (n - 3)) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hW_card, nsmul_eq_mul]
  have hpow : (1 - p ^ 2) ^ (n - 2) = (1 - p ^ 2) * (1 - p ^ 2) ^ (n - 3) := by
    have hexp : n - 2 = (n - 3) + 1 := by omega
    rw [hexp, pow_succ, mul_comm]
  have h1mp : 0 ≤ 1 - p ^ 2 := by nlinarith
  have hpow_nn : 0 ≤ (1 - p ^ 2) ^ (n - 3) := pow_nonneg h1mp _
  have hcoeff : (1 - p ^ 2) + ((n - 2 : ℕ) : ℝ) * p ^ 2 ≤ (n : ℝ) := by
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hn2]
    have hp2_le : p ^ 2 ≤ 1 := by nlinarith
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  calc erProbSet n p (fun G =>
        (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj w v).card < 2)
      ≤ erProbSet n p (fun G => ∀ w ∈ W, ¬ (G.Adj u w ∧ G.Adj w v)) +
        ∑ w₀ ∈ W, erProbSet n p (fun G => (G.Adj u w₀ ∧ G.Adj w₀ v) ∧
          ∀ w ∈ W.erase w₀, ¬ (G.Adj u w ∧ G.Adj w v)) :=
        hle1.trans (hle2.trans (add_le_add le_rfl hle3))
    _ = ((1 - p ^ 2) + ((n - 2 : ℕ) : ℝ) * p ^ 2) * (1 - p ^ 2) ^ (n - 3) := by
        rw [h0, hsum1, hpow]; ring
    _ ≤ (n : ℝ) * (1 - p ^ 2) ^ (n - 3) := mul_le_mul_of_nonneg_right hcoeff hpow_nn

private lemma part4 :
    ∀ p : ℝ, 0 < p → p < 1 →
      Filter.Tendsto
        (fun n : ℕ => erProbSet n p fun G =>
          G.Connected ∧ ∀ queried : Finset (Fin n), queried.card ≤ n - 2 →
            ∃ H : SimpleGraph (Fin n), H.Connected ∧ H ≠ G ∧ AgreeOnRows G H queried)
        Filter.atTop (nhds 1) := by
  intro p hp0 hp1
  have hp0' : 0 ≤ p := hp0.le
  have hp1' : p ≤ 1 := hp1.le
  let Good : ∀ n : ℕ, SimpleGraph (Fin n) → Prop := fun n G =>
    G.Connected ∧ ∀ queried : Finset (Fin n), queried.card ≤ n - 2 →
      ∃ H : SimpleGraph (Fin n), H.Connected ∧ H ≠ G ∧ AgreeOnRows G H queried
  have hbound : ∀ n : ℕ, 6 ≤ n →
      erProbSet n p (fun G => ¬ Good n G) ≤ (n : ℝ) ^ 3 * (1 - p ^ 2) ^ (n - 3) := by
    intro n hn6
    have hn3 : 3 ≤ n := by omega
    have hsub : ∀ G : SimpleGraph (Fin n), ¬ Good n G →
        ∃ pair ∈ (Finset.univ : Finset (Fin n × Fin n)),
          pair.1 ≠ pair.2 ∧
          (Finset.univ.filter fun w : Fin n => G.Adj pair.1 w ∧ G.Adj w pair.2).card < 2 := by
      intro G hng
      by_contra hall
      push Not at hall
      exact hng (common_neighbors_suffices hn3 G fun x y hxy => hall (x, y) (Finset.mem_univ _) hxy)
    have hle1 := erProbSet_mono n hp0' hp1' hsub
    have hle2 := erProbSet_biUnion_le n hp0' hp1' (Finset.univ : Finset (Fin n × Fin n))
      (fun pair G => pair.1 ≠ pair.2 ∧
        (Finset.univ.filter fun w : Fin n => G.Adj pair.1 w ∧ G.Adj w pair.2).card < 2)
    have hterm : ∀ pair : Fin n × Fin n,
        erProbSet n p (fun G => pair.1 ≠ pair.2 ∧
          (Finset.univ.filter fun w : Fin n => G.Adj pair.1 w ∧ G.Adj w pair.2).card < 2) ≤
        (n : ℝ) * (1 - p ^ 2) ^ (n - 3) := by
      intro ⟨u, v⟩
      by_cases huv : u = v
      · subst huv
        have : erProbSet n p (fun G => u ≠ u ∧
            (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj w u).card < 2) = 0 := by
          simp [erProbSet]
        rw [this]
        have h1mp : 0 ≤ 1 - p ^ 2 := by nlinarith
        positivity
      · exact (erProbSet_mono n hp0' hp1' fun _ h => h.2).trans
          (erProb_lt_two_cn hn3 hp0' hp1' huv)
    calc erProbSet n p (fun G => ¬ Good n G)
        ≤ ∑ pair : Fin n × Fin n, erProbSet n p (fun G => pair.1 ≠ pair.2 ∧
            (Finset.univ.filter fun w : Fin n => G.Adj pair.1 w ∧ G.Adj w pair.2).card < 2) :=
          hle1.trans hle2
      _ ≤ ∑ _pair : Fin n × Fin n, (n : ℝ) * (1 - p ^ 2) ^ (n - 3) :=
          Finset.sum_le_sum fun pair _ => hterm pair
      _ = (n : ℝ) ^ 3 * (1 - p ^ 2) ^ (n - 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  let C : ℝ := 24 / (p ^ 2 / 2) ^ 4
  have htail_le : ∀ n : ℕ, 6 ≤ n →
      (n : ℝ) ^ 3 * (1 - p ^ 2) ^ (n - 3) ≤ C / (n : ℝ) := by
    intro n hn6
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp2_pos : 0 < p ^ 2 := by positivity
    have h1mp_nn : 0 ≤ 1 - p ^ 2 := by nlinarith
    have hstep1 : 1 - p ^ 2 ≤ Real.exp (-p ^ 2) := by
      have := Real.add_one_le_exp (-p ^ 2)
      linarith
    have hpow : (1 - p ^ 2) ^ (n - 3) ≤ Real.exp (-(p ^ 2 * ((n - 3 : ℕ) : ℝ))) := by
      calc (1 - p ^ 2) ^ (n - 3)
          ≤ (Real.exp (-p ^ 2)) ^ (n - 3) := pow_le_pow_left₀ h1mp_nn hstep1 _
        _ = Real.exp (((n - 3 : ℕ) : ℝ) * (-p ^ 2)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(p ^ 2 * ((n - 3 : ℕ) : ℝ))) := by ring_nf
    have hn3_ge : (n : ℝ) / 2 ≤ ((n - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      linarith
    have hexp_le : Real.exp (-(p ^ 2 * ((n - 3 : ℕ) : ℝ))) ≤ Real.exp (-(p ^ 2 / 2 * (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hx_pos : 0 < p ^ 2 / 2 * (n : ℝ) := by positivity
    have hfac := Real.pow_div_factorial_le_exp (p ^ 2 / 2 * (n : ℝ)) hx_pos.le 4
    have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [h4] at hfac
    have hexp_inv : Real.exp (-(p ^ 2 / 2 * (n : ℝ))) ≤ 24 / (p ^ 2 / 2 * (n : ℝ)) ^ 4 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have : 1 * (p ^ 2 / 2 * (n : ℝ)) ^ 4 = (p ^ 2 / 2 * (n : ℝ)) ^ 4 / 24 * 24 := by ring
      rw [this, mul_comm 24]
      exact mul_le_mul_of_nonneg_right hfac (by norm_num : (0 : ℝ) ≤ 24)
    calc (n : ℝ) ^ 3 * (1 - p ^ 2) ^ (n - 3)
        ≤ (n : ℝ) ^ 3 * Real.exp (-(p ^ 2 / 2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hpow.trans hexp_le) (by positivity)
      _ ≤ (n : ℝ) ^ 3 * (24 / (p ^ 2 / 2 * (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = C / (n : ℝ) := by
          dsimp only [C]
          field_simp
  have hlim0 : Filter.Tendsto (fun n : ℕ => 1 - C / (n : ℝ)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ => C / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h1 := tendsto_const_div_atTop_nhds_zero_nat C
      exact h1
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim0 tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 6] with n hn6
    have hc := erProbSet_compl n p (Good n)
    have hb := (hbound n hn6).trans (htail_le n hn6)
    linarith
  · exact Filter.Eventually.of_forall fun n => erProbSet_le_one n hp0' hp1' (Good n)

end Part4

section Part5

private lemma sparse_deterministic {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hG : G.Connected)
    (hwit : ∀ u v : Fin n, u ∉ S → v ∉ S → u ≠ v →
      ∃ w ∈ S, G.Adj w u ∧ ¬ G.Adj w v ∧ ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v)) :
    ∀ H : SimpleGraph (Fin n), H.Connected → AgreeOnRows G H S → G = H := by
  intro H hH hagree
  have hHleG : ∀ u v : Fin n, H.Adj u v → G.Adj u v := by
    intro u v huv
    by_cases hu : u ∈ S
    · rw [← SimpleGraph.dist_eq_one_iff_adj, hagree u hu v, SimpleGraph.dist_eq_one_iff_adj]
      exact huv
    by_cases hv : v ∈ S
    · rw [G.adj_comm, ← SimpleGraph.dist_eq_one_iff_adj, hagree v hv u,
        SimpleGraph.dist_eq_one_iff_adj]
      exact huv.symm
    by_contra hng
    obtain ⟨w, hwS, hwu, hnwv, huniq⟩ := hwit u v hu hv huv.ne
    have hdwv_ge : 3 ≤ G.dist w v := by
      have hne : w ≠ v := fun h => hv (h ▸ hwS)
      have h0 : G.dist w v ≠ 0 := fun h => hne ((dist_eq_zero_iff_of_connected hG w v).mp h)
      have h1 : G.dist w v ≠ 1 := fun h => hnwv (SimpleGraph.dist_eq_one_iff_adj.mp h)
      have h2 : G.dist w v ≠ 2 := by
        intro h2
        obtain ⟨_, _, z, hwz, hzv⟩ := (dist_eq_two_iff hG w v).mp h2
        by_cases hzu : z = u
        · subst hzu; exact hng hzv
        · exact huniq z hzu ⟨hwz, hzv⟩
      omega
    have htri := dist_triangle_of_connected hH w u v
    rw [← hagree w hwS v, ← hagree w hwS u,
      SimpleGraph.dist_eq_one_iff_adj.mpr hwu,
      SimpleGraph.dist_eq_one_iff_adj.mpr huv] at htri
    omega
  ext u v
  refine ⟨fun huv => ?_, hHleG u v⟩
  by_cases hu : u ∈ S
  · rw [← SimpleGraph.dist_eq_one_iff_adj, ← hagree u hu v, SimpleGraph.dist_eq_one_iff_adj]
    exact huv
  by_cases hv : v ∈ S
  · rw [H.adj_comm, ← SimpleGraph.dist_eq_one_iff_adj, ← hagree v hv u,
      SimpleGraph.dist_eq_one_iff_adj]
    exact huv.symm
  obtain ⟨w, hwS, hwu, hnwv, huniq⟩ := hwit u v hu hv huv.ne
  have hne : w ≠ v := fun h => hv (h ▸ hwS)
  have hG2 : G.dist w v = 2 :=
    (dist_eq_two_iff hG w v).mpr ⟨hne, hnwv, u, hwu, huv⟩
  have hH2 : H.dist w v = 2 := by rw [← hagree w hwS v, hG2]
  obtain ⟨_, _, z, hwz, hzv⟩ := (dist_eq_two_iff hH w v).mp hH2
  have hzu : z = u := by
    by_contra hne'
    exact huniq z hne' ⟨hHleG w z hwz, hHleG z v hzv⟩
  subst hzu
  exact hzv

private lemma erProb_not_connected_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    erProbSet n p (fun G => ¬ G.Connected) ≤
      ∑ a ∈ Finset.Icc 1 (n / 2), ((n : ℝ) * Real.exp (-(p * (n : ℝ) / 2))) ^ a := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Cuts : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun A : Finset (Fin n) => 1 ≤ A.card ∧ A.card ≤ n / 2
  have hcut : ∀ G : SimpleGraph (Fin n), ¬ G.Connected →
      ∃ A ∈ Cuts, ∀ x ∈ A, ∀ y ∉ A, ¬ G.Adj x y := by
    intro G hnc
    have hnotall : ¬ ∀ u v : Fin n, G.Reachable u v := fun h => hnc (SimpleGraph.Connected.mk h)
    push Not at hnotall
    obtain ⟨u₀, v₀, hnr⟩ := hnotall
    let C0 : Finset (Fin n) := Finset.univ.filter fun x => G.Reachable u₀ x
    have hu0 : u₀ ∈ C0 := by simp [C0]
    have hv0 : v₀ ∉ C0 := by simp [C0, hnr]
    have hC0_pos : 1 ≤ C0.card := Finset.one_le_card.mpr ⟨u₀, hu0⟩
    have hC0_lt : C0.card < n := by
      calc C0.card < (Finset.univ : Finset (Fin n)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ _, fun h => hv0 (h ▸ Finset.mem_univ v₀)⟩)
        _ = n := Fintype.card_fin n
    by_cases hhalf : C0.card ≤ n / 2
    · refine ⟨C0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0_pos, hhalf⟩, fun x hx y hy hxy => ?_⟩
      simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hy (hx.trans hxy.reachable)
    · refine ⟨C0ᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, fun x hx y hy hxy => ?_⟩
      · rw [Finset.card_compl, Fintype.card_fin]; omega
      · rw [Finset.card_compl, Fintype.card_fin]; omega
      · simp only [Finset.mem_compl, C0, Finset.mem_filter, Finset.mem_univ, true_and,
          not_not] at hx hy
        exact hx (hy.trans hxy.symm.reachable)
  have hcutProb : ∀ A : Finset (Fin n),
      erProbSet n p (fun G => ∀ x ∈ A, ∀ y ∉ A, ¬ G.Adj x y) =
        (1 - p) ^ (A.card * (n - A.card)) := by
    intro A
    let S : Finset (EdgeType n) :=
      Finset.univ.filter fun e => ∃ x ∈ A, ∃ y ∉ A, e.1 = s(x, y)
    have hEq : (fun G : SimpleGraph (Fin n) => ∀ x ∈ A, ∀ y ∉ A, ¬ G.Adj x y) =
        (fun G => ∀ e ∈ S, ¬ e.1 ∈ G.edgeSet) := by
      funext G
      apply propext
      constructor
      · intro h e he
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
        obtain ⟨x, hx, y, hy, heq⟩ := he
        rw [heq, SimpleGraph.mem_edgeSet]
        exact h x hx y hy
      · intro h x hx y hy hadj
        have hxy : x ≠ y := fun heq => hy (heq ▸ hx)
        have hmem : mkEdge hxy ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x, hx, y, hy, rfl⟩
        exact h (mkEdge hxy) hmem hadj
    have hScard : S.card = A.card * (n - A.card) := by
      have hAc : Aᶜ.card = n - A.card := by rw [Finset.card_compl, Fintype.card_fin]
      rw [← hAc, ← Finset.card_product]
      refine Finset.card_bij
        (fun e he =>
          let h := (Finset.mem_filter.mp he).2
          let x := Classical.choose h
          let hx := Classical.choose_spec h
          let y := Classical.choose hx.2
          (x, y))
        (fun e he => by
          have h := (Finset.mem_filter.mp he).2
          have hx := Classical.choose_spec h
          have hy := Classical.choose_spec hx.2
          exact Finset.mem_product.mpr ⟨hx.1, Finset.mem_compl.mpr hy.1⟩)
        (fun e₁ he₁ e₂ he₂ heq => by
          have hx₁ := Classical.choose_spec (Finset.mem_filter.mp he₁).2
          have hy₁ := Classical.choose_spec hx₁.2
          have hx₂ := Classical.choose_spec (Finset.mem_filter.mp he₂).2
          have hy₂ := Classical.choose_spec hx₂.2
          have hfst := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          dsimp only at hfst hsnd
          apply Subtype.ext
          rw [hy₁.2, hy₂.2]
          exact congrArg₂ (fun a b => s(a, b)) hfst hsnd)
        (fun ⟨x, y⟩ hxy => by
          rw [Finset.mem_product, Finset.mem_compl] at hxy
          have hne : x ≠ y := fun h => hxy.2 (h ▸ hxy.1)
          have hmem : mkEdge hne ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨x, hxy.1, y, hxy.2, rfl⟩
          refine ⟨mkEdge hne, hmem, ?_⟩
          have hx := Classical.choose_spec (Finset.mem_filter.mp hmem).2
          have hy := Classical.choose_spec hx.2
          have hs : s(x, y) = s(Classical.choose (Finset.mem_filter.mp hmem).2,
              Classical.choose hx.2) := hy.2
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1.symm h2.symm
          · exfalso; exact hxy.2 (h2 ▸ hx.1))
    rw [hEq, erProbSet_no_edges, hScard]
  have hle := (erProbSet_mono n hp0 hp1 hcut).trans (erProbSet_biUnion_le n hp0 hp1 Cuts _)
  simp_rw [hcutProb] at hle
  have hgroup : ∑ A ∈ Cuts, (1 - p) ^ (A.card * (n - A.card)) =
      ∑ a ∈ Finset.Icc 1 (n / 2),
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, (1 - p) ^ (A.card * (n - A.card)) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext A
      simp only [Cuts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h => ⟨A.card, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro A ha hb
      rw [Finset.mem_powersetCard] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hgroup] at hle
  refine hle.trans (Finset.sum_le_sum fun a ha => ?_)
  rw [Finset.mem_Icc] at ha
  have h1 : ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        (1 - p) ^ (A.card * (n - A.card)) =
      (n.choose a : ℝ) * (1 - p) ^ (a * (n - a)) := by
    have : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        (1 - p) ^ (A.card * (n - A.card)) = (1 - p) ^ (a * (n - a)) := by
      intro A hA
      rw [(Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]
  have hch : (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by
    exact_mod_cast Nat.choose_le_pow n a
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have hstep : 1 - p ≤ Real.exp (-p) := by have := Real.add_one_le_exp (-p); linarith
  have hpow : (1 - p) ^ (a * (n - a)) ≤ (Real.exp (-(p * (n : ℝ) / 2))) ^ a := by
    calc (1 - p) ^ (a * (n - a))
        ≤ (Real.exp (-p)) ^ (a * (n - a)) := pow_le_pow_left₀ h1mp_nn hstep _
      _ = Real.exp (((a * (n - a) : ℕ) : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((a : ℝ) * (-(p * (n : ℝ) / 2))) := by
          apply Real.exp_le_exp.mpr
          have hna : (n : ℝ) / 2 ≤ ((n - a : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            have : (a : ℝ) ≤ (n : ℝ) / 2 := by
              have h2a : 2 * a ≤ n := by omega
              have : (2 : ℝ) * (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2a
              linarith
            linarith
          rw [Nat.cast_mul]
          have hap : 0 ≤ (a : ℝ) * p := mul_nonneg (Nat.cast_nonneg a) hp0
          nlinarith
      _ = (Real.exp (-(p * (n : ℝ) / 2))) ^ a := by rw [Real.exp_nat_mul]
  calc (n.choose a : ℝ) * (1 - p) ^ (a * (n - a))
      ≤ (n : ℝ) ^ a * (Real.exp (-(p * (n : ℝ) / 2))) ^ a :=
        mul_le_mul hch hpow (pow_nonneg h1mp_nn _) (by positivity)
    _ = ((n : ℝ) * Real.exp (-(p * (n : ℝ) / 2))) ^ a := by rw [mul_pow]

private lemma erProb_deg_ge_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : Fin n) (D : ℕ) :
    erProbSet n p (fun G => D ≤ (Finset.univ.filter fun z : Fin n => G.Adj v z).card) ≤
      (1 + p) ^ (n - 1) / (2 : ℝ) ^ D := by
  have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  rw [le_div_iff₀ h2D_pos]
  let Iv : Finset (EdgeType n) := Finset.univ.filter fun e => v ∈ e.1
  have hIv_card : Iv.card = n - 1 := by
    have heq : (Finset.univ.erase v : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    rw [← heq]
    refine Finset.card_bij
      (fun e he =>
        let hne : ∃ z : Fin n, z ≠ v ∧ e.1 = s(v, z) := by
          have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
          obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hv
          refine ⟨z, fun hzv => e.2 (hz.symm ▸ hzv ▸ Sym2.mk_isDiag_iff.mpr rfl), hz⟩
        Classical.choose hne)
      (fun e he => by
        have hspec := Classical.choose_spec (show ∃ z : Fin n, z ≠ v ∧ e.1 = s(v, z) by
          have hv : v ∈ e.1 := (Finset.mem_filter.mp he).2
          obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hv
          exact ⟨z, fun hzv => e.2 (hz.symm ▸ hzv ▸ Sym2.mk_isDiag_iff.mpr rfl), hz⟩)
        exact Finset.mem_erase.mpr ⟨hspec.1, Finset.mem_univ _⟩)
      (fun e₁ he₁ e₂ he₂ heq => by
        have h1 := Classical.choose_spec (show ∃ z : Fin n, z ≠ v ∧ e₁.1 = s(v, z) by
          have hv : v ∈ e₁.1 := (Finset.mem_filter.mp he₁).2
          obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hv
          exact ⟨z, fun hzv => e₁.2 (hz.symm ▸ hzv ▸ Sym2.mk_isDiag_iff.mpr rfl), hz⟩)
        have h2 := Classical.choose_spec (show ∃ z : Fin n, z ≠ v ∧ e₂.1 = s(v, z) by
          have hv : v ∈ e₂.1 := (Finset.mem_filter.mp he₂).2
          obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hv
          exact ⟨z, fun hzv => e₂.2 (hz.symm ▸ hzv ▸ Sym2.mk_isDiag_iff.mpr rfl), hz⟩)
        apply Subtype.ext
        rw [h1.2, h2.2, heq])
      (fun z hz => by
        have hne : v ≠ z := (Finset.mem_erase.mp hz).1.symm
        have hmem : mkEdge hne ∈ Iv := by
          simp [Iv, mkEdge]
        refine ⟨mkEdge hne, hmem, ?_⟩
        have hspec := Classical.choose_spec (show ∃ w : Fin n, w ≠ v ∧ (mkEdge hne).1 = s(v, w) by
          exact ⟨z, hne.symm, rfl⟩)
        have hs : s(v, z) = s(v, Classical.choose _) := hspec.2
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2.symm
        · exact absurd h1 hspec.1.symm)
  have hdeg_eq : ∀ G : SimpleGraph (Fin n),
      (Finset.univ.filter fun z : Fin n => G.Adj v z).card =
        (Iv.filter fun e => graphEquiv n G e = true).card := by
    intro G
    refine Finset.card_bij
      (fun z hz => mkEdge (G.ne_of_adj (Finset.mem_filter.mp hz).2))
      (fun z hz => by
        have hadj := (Finset.mem_filter.mp hz).2
        simp [Iv, mkEdge, graphEquiv, hadj])
      (fun z₁ _ z₂ hz₂ heq => by
        have hs : s(v, z₁) = s(v, z₂) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (G.ne_of_adj (Finset.mem_filter.mp hz₂).2))
      (fun e he => by
        simp only [Finset.mem_filter, Iv, Finset.mem_univ, true_and, graphEquiv,
          Equiv.coe_fn_mk, decide_eq_true_eq] at he
        obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp he.1
        have hadj : G.Adj v z := by rw [← SimpleGraph.mem_edgeSet, ← hz]; exact he.2
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, Subtype.ext ?_⟩
        exact hz.symm)
  have hmgf : ∑ G : SimpleGraph (Fin n),
      erProb n p G * (2 : ℝ) ^ (Finset.univ.filter fun z : Fin n => G.Adj v z).card =
      (1 + p) ^ (n - 1) := by
    let f : EdgeType n → Bool → ℝ := fun e b =>
      if e ∈ Iv then (if b = true then 2 * p else 1 - p) else (if b = true then p else 1 - p)
    have hterm : ∀ G : SimpleGraph (Fin n),
        erProb n p G * (2 : ℝ) ^ (Finset.univ.filter fun z : Fin n => G.Adj v z).card =
          ∏ e : EdgeType n, f e (graphEquiv n G e) := by
      intro G
      rw [erProb_eq_prod, hdeg_eq G]
      have h2pow : (2 : ℝ) ^ (Iv.filter fun e => graphEquiv n G e = true).card =
          ∏ e : EdgeType n, if e ∈ Iv ∧ graphEquiv n G e = true then (2 : ℝ) else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 2
        ext e
        simp
      rw [h2pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [f]
      by_cases h1 : e ∈ Iv
      · by_cases h2 : graphEquiv n G e = true
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, if_pos h2]; ring
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), if_neg h2, mul_one]
      · by_cases h2 : graphEquiv n G e = true
        · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1), mul_one]
        · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1), mul_one]
    simp_rw [hterm, sum_prod_bool]
    have hprod : ∏ e : EdgeType n, (f e true + f e false) =
        ∏ e : EdgeType n, if e ∈ Iv then 1 + p else 1 := by
      refine Finset.prod_congr rfl fun e _ => ?_
      dsimp only [f]
      by_cases h : e ∈ Iv
      · simp only [h, ↓reduceIte, Bool.false_eq_true]; ring
      · simp only [h, ↓reduceIte, Bool.false_eq_true]; ring
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have : (Finset.univ.filter fun e : EdgeType n => e ∈ Iv) = Iv := by ext e; simp
    rw [this, hIv_card]
  rw [← hmgf]
  dsimp only [erProbSet]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun G _ => ?_
  have hnn := erProb_nonneg n hp0 hp1 G
  split_ifs with hD
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hD) hnn
  · rw [zero_mul]
    positivity

private lemma erProb_no_witness_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) {u v : Fin n} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (D : ℕ) :
    erProbSet n p (fun G =>
        (Finset.univ.filter fun z : Fin n => G.Adj v z).card ≤ D ∧
        ∀ w ∈ S, ¬ (G.Adj w u ∧ ¬ G.Adj w v ∧
          ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v))) ≤
      (1 - p * (1 - p) ^ D) ^ (S.card - D) := by
  let Iv : Finset (EdgeType n) := Finset.univ.filter fun e => v ∈ e.1
  let GoodA : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun A : Finset (Fin n) => v ∉ A ∧ A.card ≤ D
  have hpart : erProbSet n p (fun G =>
        (Finset.univ.filter fun z : Fin n => G.Adj v z).card ≤ D ∧
        ∀ w ∈ S, ¬ (G.Adj w u ∧ ¬ G.Adj w v ∧
          ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v))) =
      ∑ A ∈ GoodA, erProbSet n p (fun G =>
        (Finset.univ.filter fun z : Fin n => G.Adj v z) = A ∧
        ∀ w ∈ S, ¬ (G.Adj w u ∧ ¬ G.Adj w v ∧
          ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v))) := by
    dsimp only [erProbSet]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun G _ => ?_
    let NG := Finset.univ.filter fun z : Fin n => G.Adj v z
    have hvNG : v ∉ NG := by simp [NG]
    by_cases hcond : NG.card ≤ D ∧
        ∀ w ∈ S, ¬ (G.Adj w u ∧ ¬ G.Adj w v ∧
          ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v))
    · simp only [NG] at hcond
      rw [if_pos hcond]
      have hmem : NG ∈ GoodA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvNG, hcond.1⟩
      rw [Finset.sum_eq_single NG]
      · exact (if_pos ⟨rfl, hcond.2⟩).symm
      · intro A _ hne
        exact if_neg fun h => hne h.1.symm
      · intro hnot; exact absurd hmem hnot
    · simp only [NG] at hcond
      rw [if_neg hcond]
      symm
      refine Finset.sum_eq_zero fun A hA => ?_
      have hAD := (Finset.mem_filter.mp hA).2.2
      by_cases hEq : (Finset.univ.filter fun z : Fin n => G.Adj v z) = A
      · exact if_neg fun h => hcond ⟨hEq ▸ hAD, h.2⟩
      · exact if_neg fun h => hEq h.1
  rw [hpart]
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have hq_le1 : p * (1 - p) ^ D ≤ 1 := by
    calc p * (1 - p) ^ D ≤ p * 1 ^ D := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1mp_nn (by linarith) _) hp0
      _ = p := by simp
      _ ≤ 1 := hp1
  have h1mq_nn : 0 ≤ 1 - p * (1 - p) ^ D := by linarith
  have h1mq_le1 : 1 - p * (1 - p) ^ D ≤ 1 := by
    have : 0 ≤ p * (1 - p) ^ D := mul_nonneg hp0 (pow_nonneg h1mp_nn _)
    linarith
  have hA_bound : ∀ A ∈ GoodA,
      erProbSet n p (fun G =>
        (Finset.univ.filter fun z : Fin n => G.Adj v z) = A ∧
        ∀ w ∈ S, ¬ (G.Adj w u ∧ ¬ G.Adj w v ∧
          ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v))) ≤
      erProbSet n p (fun G => (Finset.univ.filter fun z : Fin n => G.Adj v z) = A) *
        (1 - p * (1 - p) ^ D) ^ (S.card - D) := by
    intro A hA
    have hvA : v ∉ A := (Finset.mem_filter.mp hA).2.1
    have hAD : A.card ≤ D := (Finset.mem_filter.mp hA).2.2
    let SA : Finset (Fin n) := S \ A
    let Au : Finset (Fin n) := A.erase u
    let idxSet : Finset (Option (Fin n)) := insert none (SA.image some)
    let B : Option (Fin n) → Finset (EdgeType n)
      | none => Iv
      | some w =>
        if hw : w ∈ SA then
          have hwu : w ≠ u := fun h => hu (h ▸ (Finset.mem_sdiff.mp hw).1)
          insert (mkEdge hwu) (Au.attach.image fun z =>
            mkEdge (show w ≠ z.1 from fun h => (Finset.mem_sdiff.mp hw).2
              (h ▸ (Finset.mem_erase.mp z.2).2)))
        else ∅
    have hB_mem : ∀ w (hw : w ∈ SA) (e : EdgeType n), e ∈ B (some w) ↔
        e.1 = s(w, u) ∨ ∃ z ∈ Au, e.1 = s(w, z) := by
      intro w hw e
      simp only [B, hw, ↓reduceDIte, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      constructor
      · rintro (rfl | ⟨z, hz, rfl⟩)
        · left; rfl
        · right; exact ⟨z, hz, rfl⟩
      · rintro (h | ⟨z, hz, h⟩)
        · left; exact Subtype.ext h
        · right; exact ⟨z, hz, Subtype.ext h.symm⟩
    have hB_disj : Set.PairwiseDisjoint (idxSet : Set (Option (Fin n))) B := by
      intro i hi j hj hij
      change Disjoint (B i) (B j)
      rw [Finset.disjoint_left]
      intro e hei hej
      have hnone_disj : ∀ w ∈ SA, e ∈ Iv → e ∈ B (some w) → False := by
        intro w hw heIv heBw
        have hv_mem : v ∈ e.1 := (Finset.mem_filter.mp heIv).2
        rw [hB_mem w hw] at heBw
        rcases heBw with heq | ⟨z, hz, heq⟩
        · rw [heq, Sym2.mem_iff] at hv_mem
          rcases hv_mem with rfl | rfl
          · exact hv (Finset.mem_sdiff.mp hw).1
          · exact huv rfl
        · rw [heq, Sym2.mem_iff] at hv_mem
          rcases hv_mem with rfl | rfl
          · exact hv (Finset.mem_sdiff.mp hw).1
          · exact hvA (Finset.mem_erase.mp hz).2
      cases i with
      | none =>
        cases j with
        | none => exact hij rfl
        | some w =>
          have hw : w ∈ SA := by simpa [idxSet] using hj
          exact hnone_disj w hw hei hej
      | some w₁ =>
        have hw₁ : w₁ ∈ SA := by simpa [idxSet] using hi
        cases j with
        | none => exact hnone_disj w₁ hw₁ hej hei
        | some w₂ =>
          have hw₂ : w₂ ∈ SA := by simpa [idxSet] using hj
          have hwne : w₁ ≠ w₂ := fun h => hij (congrArg some h)
          rw [hB_mem w₁ hw₁] at hei
          rw [hB_mem w₂ hw₂] at hej
          have h1 : ∀ z, z = u ∨ z ∈ Au → z ∉ SA := by
            intro z hz hSA
            rcases hz with rfl | hz
            · exact hu (Finset.mem_sdiff.mp hSA).1
            · exact (Finset.mem_sdiff.mp hSA).2 (Finset.mem_erase.mp hz).2
          rcases hei with h1e | ⟨z₁, hz₁, h1e⟩ <;> rcases hej with h2e | ⟨z₂, hz₂, h2e⟩
          · have hs : s(w₁, u) = s(w₂, u) := h1e.symm.trans h2e
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h, _⟩ | ⟨h, _⟩
            · exact hwne h
            · exact h1 u (Or.inl rfl) (h ▸ hw₁)
          · have hs : s(w₁, u) = s(w₂, z₂) := h1e.symm.trans h2e
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h, _⟩ | ⟨h, _⟩
            · exact hwne h
            · exact h1 z₂ (Or.inr hz₂) (h ▸ hw₁)
          · have hs : s(w₁, z₁) = s(w₂, u) := h1e.symm.trans h2e
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h, _⟩ | ⟨h, _⟩
            · exact hwne h
            · exact h1 u (Or.inl rfl) (h ▸ hw₁)
          · have hs : s(w₁, z₁) = s(w₂, z₂) := h1e.symm.trans h2e
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h, _⟩ | ⟨h, _⟩
            · exact hwne h
            · exact h1 z₂ (Or.inr hz₂) (h ▸ hw₁)
    let E : ∀ i : Option (Fin n), (B i → Bool) → Prop
      | none => fun x => ∀ e : Iv, x e = decide (∃ z ∈ A, e.1 = s(v, z))
      | some w => fun x =>
          ¬ ∀ e : B (some w), x e = decide (e.1 = s(w, u))
    have hE_none : ∀ G : SimpleGraph (Fin n),
        (Finset.univ.filter fun z : Fin n => G.Adj v z) = A ↔
        E none (fun e => graphEquiv n G e.1) := by
      intro G
      dsimp only [E, graphEquiv, Equiv.coe_fn_mk]
      constructor
      · intro hEq ⟨e, heIv⟩
        have hv_mem : v ∈ e.1 := (Finset.mem_filter.mp heIv).2
        obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hv_mem
        have hmemA : (∃ z' ∈ A, e.1 = s(v, z')) ↔ z ∈ A := by
          constructor
          · rintro ⟨z', hz', heq⟩
            have hs : s(v, z) = s(v, z') := hz.symm.trans heq
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨_, rfl⟩ | ⟨_, hzv'⟩
            · exact hz'
            · exact absurd hzv'.symm (fun h => e.2 (hz ▸ h ▸ Sym2.mk_isDiag_iff.mpr rfl))
          · intro hzA; exact ⟨z, hzA, hz⟩
        have hmemG : e.1 ∈ G.edgeSet ↔ z ∈ A := by
          rw [hz, SimpleGraph.mem_edgeSet, ← hEq]
          simp
        simp [hmemA, hmemG]
      · intro hall
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hzv : v = z
        · subst hzv; simp [hvA]
        · have hmem : mkEdge hzv ∈ Iv := by simp [Iv, mkEdge]
          have h := hall ⟨mkEdge hzv, hmem⟩
          have hmemA : (∃ z' ∈ A, s(v, z) = s(v, z')) ↔ z ∈ A := by
            constructor
            · rintro ⟨z', hz', hs⟩
              rw [Sym2.eq_iff] at hs
              rcases hs with ⟨_, rfl⟩ | ⟨_, hzv'⟩
              · exact hz'
              · exact absurd hzv'.symm hzv
            · intro hzA; exact ⟨z, hzA, rfl⟩
          have : (G.Adj v z) = (z ∈ A) := by
            have := congrArg (· = true) h
            simp only [decide_eq_true_eq, mkEdge, SimpleGraph.mem_edgeSet, hmemA] at this
            exact this
          exact eq_iff_iff.mp this
    have hE_some : ∀ (G : SimpleGraph (Fin n)) (w : Fin n) (hw : w ∈ SA),
        (Finset.univ.filter fun z : Fin n => G.Adj v z) = A →
        (¬ (G.Adj w u ∧ ¬ G.Adj w v ∧ ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v))) →
        E (some w) (fun e => graphEquiv n G e.1) := by
      intro G w hw hNG hnot hgood
      have hwu : w ≠ u := fun h => hu (h ▸ (Finset.mem_sdiff.mp hw).1)
      have hnwv : ¬ G.Adj w v := by
        intro hadj
        have : w ∈ A := by rw [← hNG]; simp [hadj.symm]
        exact (Finset.mem_sdiff.mp hw).2 this
      have hadj_wu : G.Adj w u := by
        have hmem : mkEdge hwu ∈ B (some w) := (hB_mem w hw _).mpr (Or.inl rfl)
        have h := hgood ⟨mkEdge hwu, hmem⟩
        simp only [graphEquiv, Equiv.coe_fn_mk, mkEdge, decide_true, decide_eq_true_eq,
          SimpleGraph.mem_edgeSet] at h
        exact h
      refine hnot ⟨hadj_wu, hnwv, fun z hzu ⟨hwz, hzv⟩ => ?_⟩
      have hzA : z ∈ A := by rw [← hNG]; simp [hzv.symm]
      have hzAu : z ∈ Au := Finset.mem_erase.mpr ⟨hzu, hzA⟩
      have hne_wz : w ≠ z := hwz.ne
      have hmem : mkEdge hne_wz ∈ B (some w) := (hB_mem w hw _).mpr (Or.inr ⟨z, hzAu, rfl⟩)
      have h := hgood ⟨mkEdge hne_wz, hmem⟩
      have hns : s(w, z) ≠ s(w, u) := by
        intro hs
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact hzu h1
        · exact hwu h1
      simp only [graphEquiv, Equiv.coe_fn_mk, mkEdge, hns, decide_false,
        decide_eq_false_iff_not, SimpleGraph.mem_edgeSet] at h
      exact h hwz
    have hsub : ∀ G : SimpleGraph (Fin n),
        ((Finset.univ.filter fun z : Fin n => G.Adj v z) = A ∧
          ∀ w ∈ S, ¬ (G.Adj w u ∧ ¬ G.Adj w v ∧
            ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v))) →
        ∀ i ∈ idxSet, E i (fun e => graphEquiv n G e.1) := by
      intro G ⟨hNG, hnot⟩ i hi
      cases i with
      | none => exact (hE_none G).mp hNG
      | some w =>
        have hw : w ∈ SA := by simpa [idxSet] using hi
        exact hE_some G w hw hNG (hnot w (Finset.mem_sdiff.mp hw).1)
    have hmono := erProbSet_mono n hp0 hp1 hsub
    rw [erProbSet_blocks n p idxSet B hB_disj E] at hmono
    have hnone_not : (none : Option (Fin n)) ∉ SA.image some := by simp
    rw [Finset.prod_insert hnone_not] at hmono
    have hnone_eq : blockProb p (B none) (E none) =
        erProbSet n p (fun G => (Finset.univ.filter fun z : Fin n => G.Adj v z) = A) := by
      have h1 := erProbSet_blocks n p ({none} : Finset (Option (Fin n))) B
        (by intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab) E
      rw [Finset.prod_singleton] at h1
      rw [← h1]
      congr 1
      funext G
      simp [hE_none G]
    rw [hnone_eq] at hmono
    have hprob_some : ∀ w ∈ SA, blockProb p (B (some w)) (E (some w)) ≤ 1 - p * (1 - p) ^ D := by
      intro w hw
      have hwu : w ≠ u := fun h => hu (h ▸ (Finset.mem_sdiff.mp hw).1)
      let t : B (some w) → Bool := fun e => decide (e.1.1 = s(w, u))
      have hcompl := blockProb_compl p (B (some w)) (fun x => x = t)
      have hEqE : E (some w) = fun x => ¬ (x = t) := by
        funext x; simp [E, t, funext_iff]
      rw [hEqE]
      have hcyl := blockProb_cylinder p (B (some w)) t
      have hwu_mem : (⟨mkEdge hwu, (hB_mem w hw _).mpr (Or.inl rfl)⟩ : B (some w)) ∈
          (Finset.univ : Finset (B (some w))) := Finset.mem_univ _
      have hprod_t : ∏ e : B (some w), (if t e = true then p else 1 - p) =
          p * (1 - p) ^ ((B (some w)).card - 1) := by
        let e0 : B (some w) := ⟨mkEdge hwu, (hB_mem w hw _).mpr (Or.inl rfl)⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e0)]
        have ht0 : t e0 = true := by simp [t, e0, mkEdge]
        have ht_rest : ∀ e ∈ (Finset.univ : Finset (B (some w))).erase e0, t e = false := by
          intro e he
          have hne : e ≠ e0 := (Finset.mem_erase.mp he).1
          simp only [t, decide_eq_false_iff_not]
          intro heq
          exact hne (Subtype.ext (Subtype.ext heq))
        rw [ht0, if_pos rfl]
        congr 1
        calc ∏ e ∈ (Finset.univ : Finset (B (some w))).erase e0, (if t e = true then p else 1 - p)
            = ∏ _e ∈ (Finset.univ : Finset (B (some w))).erase e0, (1 - p) :=
                Finset.prod_congr rfl fun e he => by simp [ht_rest e he]
          _ = (1 - p) ^ ((B (some w)).card - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ e0),
                  Finset.card_univ, Fintype.card_coe]
      have hBcard_le : (B (some w)).card - 1 ≤ D := by
        have hle_ins : (B (some w)).card ≤ 1 + Au.card := by
          dsimp only [B]
          rw [dif_pos hw]
          have h1 := Finset.card_insert_le (mkEdge hwu)
            (Au.attach.image fun z => mkEdge (show w ≠ z.1 from fun h =>
              (Finset.mem_sdiff.mp hw).2 (h ▸ (Finset.mem_erase.mp z.2).2)))
          have h2 : (Au.attach.image fun z => mkEdge (show w ≠ z.1 from fun h =>
              (Finset.mem_sdiff.mp hw).2 (h ▸ (Finset.mem_erase.mp z.2).2))).card ≤ Au.attach.card :=
            Finset.card_image_le
          rw [Finset.card_attach] at h2
          omega
        have hAu_le : Au.card ≤ A.card := Finset.card_erase_le
        omega
      have hpow_ge : p * (1 - p) ^ D ≤ p * (1 - p) ^ ((B (some w)).card - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hp0
        exact pow_le_pow_of_le_one h1mp_nn (by linarith) hBcard_le
      linarith
    have hprod_le : ∏ i ∈ SA.image some, blockProb p (B i) (E i) ≤
        (1 - p * (1 - p) ^ D) ^ (S.card - D) := by
      rw [Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
      have hnn_bp : ∀ w ∈ SA, 0 ≤ blockProb p (B (some w)) (E (some w)) := by
        intro w _
        dsimp only [blockProb]
        refine Finset.sum_nonneg fun x _ => ?_
        split_ifs
        · exact Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
        · exact le_rfl
      calc ∏ w ∈ SA, blockProb p (B (some w)) (E (some w))
          ≤ ∏ _w ∈ SA, (1 - p * (1 - p) ^ D) :=
            Finset.prod_le_prod hnn_bp hprob_some
        _ = (1 - p * (1 - p) ^ D) ^ SA.card := Finset.prod_const _
        _ ≤ (1 - p * (1 - p) ^ D) ^ (S.card - D) := by
            refine pow_le_pow_of_le_one h1mq_nn h1mq_le1 ?_
            have hsdiff : S.card - A.card ≤ SA.card := Finset.le_card_sdiff A S
            omega
    exact hmono.trans (mul_le_mul_of_nonneg_left hprod_le
      (erProbSet_nonneg n hp0 hp1 _))
  have hsumA : ∑ A ∈ GoodA, erProbSet n p
      (fun G => (Finset.univ.filter fun z : Fin n => G.Adj v z) = A) ≤ 1 := by
    rw [← sum_erProb_eq_one n p]
    dsimp only [erProbSet]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun G _ => ?_
    let NG := Finset.univ.filter fun z : Fin n => G.Adj v z
    by_cases hmem : NG ∈ GoodA
    · rw [Finset.sum_eq_single NG]
      · simp [NG]
      · intro A _ hne; simp [NG, Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    · refine (Finset.sum_eq_zero fun A hA => ?_).trans_le (erProb_nonneg n hp0 hp1 G)
      rw [if_neg]
      intro heq
      exact hmem (by rw [show NG = A from heq]; exact hA)
  calc ∑ A ∈ GoodA, erProbSet n p (fun G =>
        (Finset.univ.filter fun z : Fin n => G.Adj v z) = A ∧
        ∀ w ∈ S, ¬ (G.Adj w u ∧ ¬ G.Adj w v ∧
          ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v)))
      ≤ ∑ A ∈ GoodA,
          erProbSet n p (fun G => (Finset.univ.filter fun z : Fin n => G.Adj v z) = A) *
            (1 - p * (1 - p) ^ D) ^ (S.card - D) :=
        Finset.sum_le_sum hA_bound
    _ = (∑ A ∈ GoodA, erProbSet n p (fun G => (Finset.univ.filter fun z : Fin n => G.Adj v z) = A)) *
          (1 - p * (1 - p) ^ D) ^ (S.card - D) := by rw [← Finset.sum_mul]
    _ ≤ 1 * (1 - p * (1 - p) ^ D) ^ (S.card - D) :=
        mul_le_mul_of_nonneg_right hsumA (pow_nonneg h1mq_nn _)
    _ = (1 - p * (1 - p) ^ D) ^ (S.card - D) := one_mul _

private lemma part5_card :
    Filter.Tendsto (fun n : ℕ => ((sparseQuerySet n).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 5)).comp
      tendsto_natCast_atTop_atTop
    exact h1.congr fun n => by simp [neg_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcard_le : ((sparseQuerySet n).card : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 5) := by
    have h1 : (sparseQuerySet n).card ≤ ⌊(n : ℝ) ^ ((4 : ℝ) / 5)⌋₊ := by
      let k := ⌊(n : ℝ) ^ ((4 : ℝ) / 5)⌋₊
      have hsub : (sparseQuerySet n).card ≤ (Finset.range k).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext h)
        have hi' : i ∈ sparseQuerySet n := hi
        simp only [sparseQuerySet, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
        exact Finset.mem_range.mpr hi'
      simpa using hsub
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  calc ((sparseQuerySet n).card : ℝ) / (n : ℝ)
      ≤ (n : ℝ) ^ ((4 : ℝ) / 5) / (n : ℝ) := div_le_div_of_nonneg_right hcard_le hn_pos.le
    _ = (n : ℝ) ^ ((4 : ℝ) / 5) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (-(1 : ℝ) / 5) := by
        rw [← Real.rpow_sub hn_pos]
        congr 1; norm_num

private lemma rpow_tenth_ge {n : ℕ} (hn : 10 ^ 10 ≤ n) : (10 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
  have h1 : ((10 : ℝ) ^ (10 : ℝ)) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have hnat : ((10 ^ 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (10 : ℝ) ^ (10 : ℝ) = ((10 ^ 10 : ℕ) : ℝ) := by norm_num
    linarith
  rw [← Real.rpow_mul (by positivity)] at h1
  norm_num at h1
  exact h1

private lemma part5_conn_bound {n : ℕ} (hn : 10 ^ 10 ≤ n) :
    erProbSet n ((n : ℝ) ^ (-(3 : ℝ) / 5)) (fun G => ¬ G.Connected) ≤
      (2 * (720 * 64)) / (n : ℝ) := by
  let p : ℝ := (n : ℝ) ^ (-(3 : ℝ) / 5)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.rpow_neg hn_pos.le, inv_le_one_iff₀]
    right
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hpn : p * (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp only [p]
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1; norm_num
  have hc0 := erProb_not_connected_le (by omega : 2 ≤ n) hp_pos.le hp_le1
  rw [hpn] at hc0
  let r : ℝ := (n : ℝ) * Real.exp (-((n : ℝ) ^ ((2 : ℝ) / 5) / 2))
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ (720 * 64) / (n : ℝ) := by
    dsimp only [r]
    have hx_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 5) / 2 := by positivity
    have hfac := Real.pow_div_factorial_le_exp ((n : ℝ) ^ ((2 : ℝ) / 5) / 2) hx_pos.le 6
    have h6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num
    rw [h6] at hfac
    have hexp_inv : Real.exp (-((n : ℝ) ^ ((2 : ℝ) / 5) / 2)) ≤
        720 / ((n : ℝ) ^ ((2 : ℝ) / 5) / 2) ^ 6 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have : 1 * ((n : ℝ) ^ ((2 : ℝ) / 5) / 2) ^ 6 =
          ((n : ℝ) ^ ((2 : ℝ) / 5) / 2) ^ 6 / 720 * 720 := by ring
      rw [this, mul_comm 720]
      exact mul_le_mul_of_nonneg_right hfac (by norm_num : (0 : ℝ) ≤ 720)
    have hpow6 : ((n : ℝ) ^ ((2 : ℝ) / 5) / 2) ^ 6 = (n : ℝ) ^ ((12 : ℝ) / 5) / 64 := by
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((2 : ℝ) / 5)),
        ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [hpow6] at hexp_inv
    have hn2_le : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ ((12 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    calc (n : ℝ) * Real.exp (-((n : ℝ) ^ ((2 : ℝ) / 5) / 2))
        ≤ (n : ℝ) * (720 / ((n : ℝ) ^ ((12 : ℝ) / 5) / 64)) :=
          mul_le_mul_of_nonneg_left hexp_inv hn_pos.le
      _ ≤ (n : ℝ) * (720 / ((n : ℝ) ^ (2 : ℝ) / 64)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hn_pos.le
          linarith
      _ = (720 * 64) / (n : ℝ) := by
          rw [Real.rpow_two]; field_simp
  have hr_half : r ≤ 1 / 2 := by
    have hn_big : (10 ^ 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc r ≤ (720 * 64) / (n : ℝ) := hr_le
      _ ≤ (720 * 64) / (10 ^ 10 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hn_big
      _ ≤ 1 / 2 := by norm_num
  have hgeom : ∑ a ∈ Finset.Icc 1 (n / 2), r ^ a ≤ 2 * r := by
    have hsub_ge : ∑ a ∈ Finset.Icc 1 (n / 2), r ^ a ≤
        ∑ a ∈ Finset.range (n / 2), r * (1 / 2 : ℝ) ^ a := by
      have hshift : ∑ a ∈ Finset.Icc 1 (n / 2), r ^ a =
          ∑ a ∈ Finset.range (n / 2), r ^ (a + 1) := by
        refine Finset.sum_bij (fun a _ => a - 1)
          (fun a ha => by rw [Finset.mem_Icc] at ha; exact Finset.mem_range.mpr (by omega))
          (fun a₁ ha₁ a₂ ha₂ h => by rw [Finset.mem_Icc] at ha₁ ha₂; omega)
          (fun b hb => ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hb; omega⟩, by omega⟩)
          (fun a ha => by rw [Finset.mem_Icc] at ha; congr 1; omega)
      rw [hshift]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn hr_half a) hr_nn
    calc ∑ a ∈ Finset.Icc 1 (n / 2), r ^ a
        ≤ ∑ a ∈ Finset.range (n / 2), r * (1 / 2 : ℝ) ^ a := hsub_ge
      _ = r * ∑ a ∈ Finset.range (n / 2), (1 / 2 : ℝ) ^ a := by rw [← Finset.mul_sum]
      _ ≤ r * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hr_nn
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 2) := by positivity
          have hdiv : ((1 / 2 : ℝ) ^ (n / 2) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (n / 2) := by ring
          rw [hdiv]
          linarith
      _ = 2 * r := mul_comm r 2
  calc erProbSet n p (fun G => ¬ G.Connected)
      ≤ ∑ a ∈ Finset.Icc 1 (n / 2), r ^ a := hc0
    _ ≤ 2 * r := hgeom
    _ ≤ 2 * ((720 * 64) / (n : ℝ)) := mul_le_mul_of_nonneg_left hr_le (by norm_num)
    _ = (2 * (720 * 64)) / (n : ℝ) := by ring

private lemma part5_deg_bound {n : ℕ} (hn : 10 ^ 10 ≤ n) :
    let D : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 2)⌋₊
    erProbSet n ((n : ℝ) ^ (-(3 : ℝ) / 5)) (fun G =>
        ∃ v : Fin n, D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card) ≤
      (2 * (24 * 256)) / (n : ℝ) := by
  intro D
  let p : ℝ := (n : ℝ) ^ (-(3 : ℝ) / 5)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h10 : (10 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := rpow_tenth_ge hn
  have hr2 : (n : ℝ) ^ ((2 : ℝ) / 5) = ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  have hr3 : (n : ℝ) ^ ((1 : ℝ) / 2) = ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.rpow_neg hn_pos.le, inv_le_one_iff₀]
    right
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hpn : p * (n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp only [p]
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1; norm_num
  have hD_ge : (n : ℝ) ^ ((1 : ℝ) / 2) - 1 ≤ (D : ℝ) := (Nat.sub_one_lt_floor _).le
  have hbi := erProbSet_biUnion_le n hp_pos.le hp_le1 (Finset.univ : Finset (Fin n))
    (fun v G => D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card)
  have hEq : (fun G : SimpleGraph (Fin n) =>
      ∃ v : Fin n, D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card) =
      (fun G => ∃ v ∈ (Finset.univ : Finset (Fin n)),
        D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card) := by
    funext G; simp
  rw [hEq]
  have hterm : ∀ v : Fin n,
      erProbSet n p (fun G => D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card) ≤
        (2 * (24 * 256)) / (n : ℝ) ^ 2 := by
    intro v
    have hd1 := (erProbSet_mono n hp_pos.le hp_le1 fun G (h : D < _) => h.le).trans
      (erProb_deg_ge_le hp_pos.le hp_le1 v D)
    have hnum : (1 + p) ^ (n - 1) ≤ Real.exp ((n : ℝ) ^ ((2 : ℝ) / 5)) := by
      calc (1 + p) ^ (n - 1)
          ≤ (Real.exp p) ^ (n - 1) :=
            pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp p; linarith) _
        _ = Real.exp (((n - 1 : ℕ) : ℝ) * p) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((n : ℝ) * p) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hp_pos.le
        _ = Real.exp ((n : ℝ) ^ ((2 : ℝ) / 5)) := by rw [mul_comm, hpn]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hden : Real.exp ((n : ℝ) ^ ((1 : ℝ) / 2) / 2) / 2 ≤ (2 : ℝ) ^ D := by
      have h2 : (2 : ℝ) ^ D = Real.exp ((D : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [h2, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hle : Real.exp ((n : ℝ) ^ ((1 : ℝ) / 2) / 2) ≤
          Real.exp ((D : ℝ) * Real.log 2 + Real.log 2) := by
        apply Real.exp_le_exp.mpr
        have : (D : ℝ) * Real.log 2 + Real.log 2 = ((D : ℝ) + 1) * Real.log 2 := by ring
        rw [this]
        have hD1 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (D : ℝ) + 1 := by linarith
        nlinarith
      calc Real.exp ((n : ℝ) ^ ((1 : ℝ) / 2) / 2)
          ≤ Real.exp ((D : ℝ) * Real.log 2 + Real.log 2) := hle
        _ = Real.exp ((D : ℝ) * Real.log 2) * Real.exp (Real.log 2) := Real.exp_add _ _
        _ = Real.exp ((D : ℝ) * Real.log 2) * 2 := by rw [Real.exp_log (by norm_num)]
    have hratio : (1 + p) ^ (n - 1) / (2 : ℝ) ^ D ≤
        2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2) / 4)) := by
      calc (1 + p) ^ (n - 1) / (2 : ℝ) ^ D
          ≤ Real.exp ((n : ℝ) ^ ((2 : ℝ) / 5)) / (Real.exp ((n : ℝ) ^ ((1 : ℝ) / 2) / 2) / 2) :=
            div_le_div₀ (Real.exp_pos _).le hnum (by positivity) hden
        _ = 2 * Real.exp ((n : ℝ) ^ ((2 : ℝ) / 5) - (n : ℝ) ^ ((1 : ℝ) / 2) / 2) := by
            rw [div_div_eq_mul_div, Real.exp_sub]; ring
        _ ≤ 2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2) / 4)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            rw [hr2, hr3]
            have hpow5 : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 5 =
                ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 10) := by ring
            rw [hpow5]
            have hpow4 : (0 : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 := by positivity
            nlinarith
    have hx_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) / 4 := by positivity
    have hfac := Real.pow_div_factorial_le_exp ((n : ℝ) ^ ((1 : ℝ) / 2) / 4) hx_pos.le 4
    have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [h4] at hfac
    have hexp_inv : Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2) / 4)) ≤
        (24 * 256) / (n : ℝ) ^ 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hpow4 : ((n : ℝ) ^ ((1 : ℝ) / 2) / 4) ^ 4 = (n : ℝ) ^ 2 / 256 := by
        rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)),
          ← Real.rpow_mul hn_pos.le]
        norm_num
      have : 1 * (n : ℝ) ^ 2 = ((n : ℝ) ^ ((1 : ℝ) / 2) / 4) ^ 4 / 24 * (24 * 256) := by
        rw [hpow4]; ring
      rw [this, mul_comm (24 * 256)]
      exact mul_le_mul_of_nonneg_right hfac (by norm_num : (0 : ℝ) ≤ 24 * 256)
    calc erProbSet n p (fun G => D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card)
        ≤ (1 + p) ^ (n - 1) / (2 : ℝ) ^ D := hd1
      _ ≤ 2 * Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 2) / 4)) := hratio
      _ ≤ 2 * ((24 * 256) / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
      _ = (2 * (24 * 256)) / (n : ℝ) ^ 2 := by ring
  calc erProbSet n p (fun G => ∃ v ∈ (Finset.univ : Finset (Fin n)),
          D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card)
      ≤ ∑ v : Fin n, erProbSet n p (fun G =>
          D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card) := hbi
    _ ≤ ∑ _v : Fin n, (2 * (24 * 256)) / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun v _ => hterm v
    _ = (2 * (24 * 256)) / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

private lemma part5_wit_bound {n : ℕ} (hn : 10 ^ 10 ≤ n) :
    let D : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 2)⌋₊
    let S := sparseQuerySet n
    erProbSet n ((n : ℝ) ^ (-(3 : ℝ) / 5)) (fun G =>
        ∃ pair : Fin n × Fin n,
          pair.1 ∉ S ∧ pair.2 ∉ S ∧ pair.1 ≠ pair.2 ∧
          (Finset.univ.filter fun z : Fin n => G.Adj pair.2 z).card ≤ D ∧
          ∀ w ∈ S, ¬ (G.Adj w pair.1 ∧ ¬ G.Adj w pair.2 ∧
            ∀ z : Fin n, z ≠ pair.1 → ¬ (G.Adj w z ∧ G.Adj z pair.2))) ≤
      ((15 : ℕ).factorial * (4 : ℝ) ^ 15) / (n : ℝ) := by
  intro D S
  let p : ℝ := (n : ℝ) ^ (-(3 : ℝ) / 5)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h10 : (10 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := rpow_tenth_ge hn
  have hr3 : (n : ℝ) ^ ((1 : ℝ) / 2) = ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  have hr4 : (n : ℝ) ^ ((4 : ℝ) / 5) = ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le1 : p ≤ 1 := by
    dsimp only [p]
    rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.rpow_neg hn_pos.le, inv_le_one_iff₀]
    right
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hD_le : (D : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Nat.floor_le (by positivity)
  have hS_card : S.card = ⌊(n : ℝ) ^ ((4 : ℝ) / 5)⌋₊ := by
    have hk_le : ⌊(n : ℝ) ^ ((4 : ℝ) / 5)⌋₊ ≤ n := by
      refine Nat.floor_le_of_le ?_
      calc (n : ℝ) ^ ((4 : ℝ) / 5) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    refine Finset.card_bij (fun i _ => i.1)
      (fun i hi => by
        simp only [S, sparseQuerySet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi)
      (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        exact ⟨⟨j, lt_of_lt_of_le hj' hk_le⟩, by simp [S, sparseQuerySet, hj'], rfl⟩)
      |>.trans (Finset.card_range _)
  have hS_ge : (n : ℝ) ^ ((4 : ℝ) / 5) - 1 ≤ (S.card : ℝ) := by
    rw [hS_card]; exact (Nat.sub_one_lt_floor _).le
  have hbi := erProbSet_biUnion_le n hp_pos.le hp_le1 (Finset.univ : Finset (Fin n × Fin n))
    (fun pair G => pair.1 ∉ S ∧ pair.2 ∉ S ∧ pair.1 ≠ pair.2 ∧
      (Finset.univ.filter fun z : Fin n => G.Adj pair.2 z).card ≤ D ∧
      ∀ w ∈ S, ¬ (G.Adj w pair.1 ∧ ¬ G.Adj w pair.2 ∧
        ∀ z : Fin n, z ≠ pair.1 → ¬ (G.Adj w z ∧ G.Adj z pair.2)))
  have hEq : (fun G : SimpleGraph (Fin n) =>
      ∃ pair : Fin n × Fin n,
        pair.1 ∉ S ∧ pair.2 ∉ S ∧ pair.1 ≠ pair.2 ∧
        (Finset.univ.filter fun z : Fin n => G.Adj pair.2 z).card ≤ D ∧
        ∀ w ∈ S, ¬ (G.Adj w pair.1 ∧ ¬ G.Adj w pair.2 ∧
          ∀ z : Fin n, z ≠ pair.1 → ¬ (G.Adj w z ∧ G.Adj z pair.2))) =
      (fun G => ∃ pair ∈ (Finset.univ : Finset (Fin n × Fin n)),
        pair.1 ∉ S ∧ pair.2 ∉ S ∧ pair.1 ≠ pair.2 ∧
        (Finset.univ.filter fun z : Fin n => G.Adj pair.2 z).card ≤ D ∧
        ∀ w ∈ S, ¬ (G.Adj w pair.1 ∧ ¬ G.Adj w pair.2 ∧
          ∀ z : Fin n, z ≠ pair.1 → ¬ (G.Adj w z ∧ G.Adj z pair.2))) := by
    funext G; simp
  rw [hEq]
  have hDp_le : (D : ℝ) * p ≤ 1 / 2 := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 2) * p = ((n : ℝ) ^ ((1 : ℝ) / 10))⁻¹ := by
      dsimp only [p]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; norm_num
    calc (D : ℝ) * p ≤ (n : ℝ) ^ ((1 : ℝ) / 2) * p :=
          mul_le_mul_of_nonneg_right hD_le hp_pos.le
      _ = ((n : ℝ) ^ ((1 : ℝ) / 10))⁻¹ := h1
      _ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h10
      _ ≤ 1 / 2 := by norm_num
  have h1mpD : 1 / 2 ≤ (1 - p) ^ D := by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) D
    have h1 : 1 - (D : ℝ) * p ≤ (1 - p) ^ D := by
      have : 1 + (D : ℝ) * -p = 1 - (D : ℝ) * p := by ring
      have h2 : 1 + -p = 1 - p := by ring
      rw [this, h2] at hbern
      exact hbern
    linarith
  have hSD_ge : (n : ℝ) ^ ((4 : ℝ) / 5) / 2 ≤ ((S.card - D : ℕ) : ℝ) := by
    have h10_5 : (100000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [hr3]
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h10 5
      norm_num at h5 ⊢
      exact h5
    have h10_3 : (1000 : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 3 := by
      have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h10 3
      norm_num at h3 ⊢
      exact h3
    have h5_8 : 1000 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((4 : ℝ) / 5) := by
      rw [hr3, hr4]
      have hpow8 : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 8 =
          ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 3 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 5 := by ring
      rw [hpow8]
      exact mul_le_mul_of_nonneg_right h10_3 (by positivity)
    have hD_le_S : (D : ℝ) ≤ (S.card : ℝ) := by linarith
    have hD_le_S_nat : D ≤ S.card := by exact_mod_cast hD_le_S
    rw [Nat.cast_sub hD_le_S_nat]
    linarith
  have hterm : ∀ pair : Fin n × Fin n,
      erProbSet n p (fun G => pair.1 ∉ S ∧ pair.2 ∉ S ∧ pair.1 ≠ pair.2 ∧
        (Finset.univ.filter fun z : Fin n => G.Adj pair.2 z).card ≤ D ∧
        ∀ w ∈ S, ¬ (G.Adj w pair.1 ∧ ¬ G.Adj w pair.2 ∧
          ∀ z : Fin n, z ≠ pair.1 → ¬ (G.Adj w z ∧ G.Adj z pair.2))) ≤
      ((15 : ℕ).factorial * (4 : ℝ) ^ 15) / (n : ℝ) ^ 3 := by
    intro ⟨u, v⟩
    by_cases hc : u ∉ S ∧ v ∉ S ∧ u ≠ v
    · have hw : erProbSet n p (fun G => u ∉ S ∧ v ∉ S ∧ u ≠ v ∧
          (Finset.univ.filter fun z : Fin n => G.Adj v z).card ≤ D ∧
          ∀ w ∈ S, ¬ (G.Adj w u ∧ ¬ G.Adj w v ∧
            ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v))) ≤
          (1 - p * (1 - p) ^ D) ^ (S.card - D) :=
        (erProbSet_mono n hp_pos.le hp_le1 fun _ h => h.2.2.2).trans
          (erProb_no_witness_le hp_pos.le hp_le1 S hc.1 hc.2.1 hc.2.2 D)
      have hq_ge : p / 2 ≤ p * (1 - p) ^ D := by nlinarith
      have hq_le1 : p * (1 - p) ^ D ≤ 1 := by
        calc p * (1 - p) ^ D ≤ p * 1 ^ D :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hp_pos.le
          _ ≤ 1 := by simpa using hp_le1
      have h1mq_nn : 0 ≤ 1 - p * (1 - p) ^ D := by linarith
      have hpow_exp : (1 - p * (1 - p) ^ D) ^ (S.card - D) ≤
          Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
        calc (1 - p * (1 - p) ^ D) ^ (S.card - D)
            ≤ (Real.exp (-(p * (1 - p) ^ D))) ^ (S.card - D) :=
              pow_le_pow_left₀ h1mq_nn
                (by have := Real.add_one_le_exp (-(p * (1 - p) ^ D)); linarith) _
          _ = Real.exp (((S.card - D : ℕ) : ℝ) * (-(p * (1 - p) ^ D))) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) := by
              apply Real.exp_le_exp.mpr
              have hmul : (n : ℝ) ^ ((4 : ℝ) / 5) * p = (n : ℝ) ^ ((1 : ℝ) / 5) := by
                dsimp only [p]
                rw [← Real.rpow_add hn_pos]
                congr 1; norm_num
              have : (n : ℝ) ^ ((1 : ℝ) / 5) / 4 = ((n : ℝ) ^ ((4 : ℝ) / 5) / 2) * (p / 2) := by
                rw [← hmul]; ring
              rw [this]
              nlinarith
      have hx_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 5) / 4 := by positivity
      have hfac := Real.pow_div_factorial_le_exp ((n : ℝ) ^ ((1 : ℝ) / 5) / 4) hx_pos.le 15
      have hexp_inv : Real.exp (-((n : ℝ) ^ ((1 : ℝ) / 5) / 4)) ≤
          ((15 : ℕ).factorial * (4 : ℝ) ^ 15) / (n : ℝ) ^ 3 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have hpow15 : ((n : ℝ) ^ ((1 : ℝ) / 5) / 4) ^ 15 = (n : ℝ) ^ 3 / (4 : ℝ) ^ 15 := by
          rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 5)),
            ← Real.rpow_mul hn_pos.le]
          norm_num
        have h15_pos : (0 : ℝ) < ((15 : ℕ).factorial : ℝ) := by positivity
        have : 1 * (n : ℝ) ^ 3 =
            (((n : ℝ) ^ ((1 : ℝ) / 5) / 4) ^ 15 / ((15 : ℕ).factorial : ℝ)) *
            (((15 : ℕ).factorial : ℝ) * (4 : ℝ) ^ 15) := by
          rw [hpow15]; field_simp
        rw [this, mul_comm (((15 : ℕ).factorial : ℝ) * (4 : ℝ) ^ 15)]
        exact mul_le_mul_of_nonneg_right hfac (by positivity)
      exact hw.trans (hpow_exp.trans hexp_inv)
    · have hzero : erProbSet n p (fun G => u ∉ S ∧ v ∉ S ∧ u ≠ v ∧
          (Finset.univ.filter fun z : Fin n => G.Adj v z).card ≤ D ∧
          ∀ w ∈ S, ¬ (G.Adj w u ∧ ¬ G.Adj w v ∧
            ∀ z : Fin n, z ≠ u → ¬ (G.Adj w z ∧ G.Adj z v))) = 0 := by
        dsimp only [erProbSet]
        refine Finset.sum_eq_zero fun G _ => ?_
        rw [if_neg]
        intro h
        exact hc ⟨h.1, h.2.1, h.2.2.1⟩
      rw [hzero]
      positivity
  calc erProbSet n p (fun G => ∃ pair ∈ (Finset.univ : Finset (Fin n × Fin n)),
          pair.1 ∉ S ∧ pair.2 ∉ S ∧ pair.1 ≠ pair.2 ∧
          (Finset.univ.filter fun z : Fin n => G.Adj pair.2 z).card ≤ D ∧
          ∀ w ∈ S, ¬ (G.Adj w pair.1 ∧ ¬ G.Adj w pair.2 ∧
            ∀ z : Fin n, z ≠ pair.1 → ¬ (G.Adj w z ∧ G.Adj z pair.2)))
      ≤ ∑ pair : Fin n × Fin n, erProbSet n p (fun G =>
          pair.1 ∉ S ∧ pair.2 ∉ S ∧ pair.1 ≠ pair.2 ∧
          (Finset.univ.filter fun z : Fin n => G.Adj pair.2 z).card ≤ D ∧
          ∀ w ∈ S, ¬ (G.Adj w pair.1 ∧ ¬ G.Adj w pair.2 ∧
            ∀ z : Fin n, z ≠ pair.1 → ¬ (G.Adj w z ∧ G.Adj z pair.2))) := hbi
    _ ≤ ∑ _pair : Fin n × Fin n, ((15 : ℕ).factorial * (4 : ℝ) ^ 15) / (n : ℝ) ^ 3 :=
        Finset.sum_le_sum fun pair _ => hterm pair
    _ = ((15 : ℕ).factorial * (4 : ℝ) ^ 15) / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp

private lemma part5_prob :
    Filter.Tendsto
      (fun n : ℕ => erProbSet n ((n : ℝ) ^ (-(3 : ℝ) / 5)) fun G =>
        G.Connected ∧ ∀ H : SimpleGraph (Fin n), H.Connected →
          AgreeOnRows G H (sparseQuerySet n) → G = H)
      Filter.atTop (nhds 1) := by
  let p : ℕ → ℝ := fun n => (n : ℝ) ^ (-(3 : ℝ) / 5)
  let Good : ∀ n : ℕ, SimpleGraph (Fin n) → Prop := fun n G =>
    G.Connected ∧ ∀ H : SimpleGraph (Fin n), H.Connected →
      AgreeOnRows G H (sparseQuerySet n) → G = H
  let K : ℝ := 2 * (720 * 64) + 2 * (24 * 256) + (15 : ℕ).factorial * (4 : ℝ) ^ 15
  have hbound : ∀ n : ℕ, 10 ^ 10 ≤ n →
      erProbSet n (p n) (fun G => ¬ Good n G) ≤ K / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp_pos : 0 < p n := by dsimp [p]; positivity
    have hp_le1 : p n ≤ 1 := by
      dsimp only [p]
      rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.rpow_neg hn_pos.le, inv_le_one_iff₀]
      right
      exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    let D : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 2)⌋₊
    let S := sparseQuerySet n
    have hsub : ∀ G : SimpleGraph (Fin n), ¬ Good n G →
        (¬ G.Connected) ∨
        (∃ v : Fin n, D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card) ∨
        (∃ pair : Fin n × Fin n,
          pair.1 ∉ S ∧ pair.2 ∉ S ∧ pair.1 ≠ pair.2 ∧
          (Finset.univ.filter fun z : Fin n => G.Adj pair.2 z).card ≤ D ∧
          ∀ w ∈ S, ¬ (G.Adj w pair.1 ∧ ¬ G.Adj w pair.2 ∧
            ∀ z : Fin n, z ≠ pair.1 → ¬ (G.Adj w z ∧ G.Adj z pair.2))) := by
      intro G hng
      by_cases hconn : G.Connected
      · by_cases hdeg : ∃ v : Fin n, D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card
        · exact Or.inr (Or.inl hdeg)
        · right; right
          push Not at hdeg
          by_contra hno
          push Not at hno
          refine hng ⟨hconn, sparse_deterministic G S hconn fun u v hu hv huv => ?_⟩
          obtain ⟨w, hwS, h1, h2, h3⟩ := hno (u, v) hu hv huv (hdeg v)
          exact ⟨w, hwS, h1, h2, fun z hzu ⟨ha, hb⟩ => h3 z hzu ha hb⟩
      · exact Or.inl hconn
    have h1 := erProbSet_mono n hp_pos.le hp_le1 hsub
    calc erProbSet n (p n) (fun G => ¬ Good n G)
        ≤ erProbSet n (p n) (fun G => ¬ G.Connected) +
          (erProbSet n (p n) (fun G => ∃ v : Fin n, D < (Finset.univ.filter fun z : Fin n => G.Adj v z).card) +
           erProbSet n (p n) (fun G => ∃ pair : Fin n × Fin n,
              pair.1 ∉ S ∧ pair.2 ∉ S ∧ pair.1 ≠ pair.2 ∧
              (Finset.univ.filter fun z : Fin n => G.Adj pair.2 z).card ≤ D ∧
              ∀ w ∈ S, ¬ (G.Adj w pair.1 ∧ ¬ G.Adj w pair.2 ∧
                ∀ z : Fin n, z ≠ pair.1 → ¬ (G.Adj w z ∧ G.Adj z pair.2)))) :=
          h1.trans ((erProbSet_union_le n hp_pos.le hp_le1 _ _).trans
            (add_le_add le_rfl (erProbSet_union_le n hp_pos.le hp_le1 _ _)))
      _ ≤ (2 * (720 * 64)) / (n : ℝ) +
          ((2 * (24 * 256)) / (n : ℝ) + ((15 : ℕ).factorial * (4 : ℝ) ^ 15) / (n : ℝ)) :=
          add_le_add (part5_conn_bound hn) (add_le_add (part5_deg_bound hn) (part5_wit_bound hn))
      _ = K / (n : ℝ) := by dsimp only [K]; ring
  have hlim0 : Filter.Tendsto (fun n : ℕ => 1 - K / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim0 tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (10 ^ 10)] with n hn
    change 1 - K / (n : ℝ) ≤ erProbSet n (p n) (Good n)
    have hc := erProbSet_compl n (p n) (Good n)
    have hb := hbound n hn
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp0 : 0 ≤ p n := by dsimp [p]; positivity
    have hp1 : p n ≤ 1 := by
      dsimp only [p]
      rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.rpow_neg hn_pos.le, inv_le_one_iff₀]
      right
      exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    exact erProbSet_le_one n hp0 hp1 (Good n)

end Part5

end OMA.Mo348891C2

theorem OMA.solution : type_of% @OMA.S_mo_348891_c2.main :=
  ⟨OMA.Mo348891C2.part1,
   OMA.Mo348891C2.part2,
   OMA.Mo348891C2.part3,
   OMA.Mo348891C2.part4,
   ⟨OMA.Mo348891C2.part5_card, OMA.Mo348891C2.part5_prob⟩⟩
