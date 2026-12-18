import OMAStatements.S_mo_368306
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

open OMA.S_mo_368306

namespace OMA.S_mo_368306.Proof

/-! ### Rooted tree ancestry and component lemmas -/

private def parentIter {t : Nat} (T : RootedTree t) : Nat → Fin t → Fin t
  | 0, x => x
  | k + 1, x => parentIter T k (T.parent x)

private def isAnc {t : Nat} (T : RootedTree t) (u x : Fin t) : Prop :=
  ∃ k : Nat, parentIter T k x = u

private lemma isAnc_refl {t : Nat} (T : RootedTree t) (x : Fin t) : isAnc T x x :=
  ⟨0, rfl⟩

private lemma parentIter_add {t : Nat} (T : RootedTree t) (k1 k2 : Nat) (x : Fin t) :
    parentIter T (k1 + k2) x = parentIter T k2 (parentIter T k1 x) := by
  induction k1 generalizing x with
  | zero => simp [parentIter]
  | succ k1 ih =>
    rw [Nat.succ_add]
    exact ih (T.parent x)

private lemma isAnc_trans {t : Nat} (T : RootedTree t) {u v w : Fin t}
    (h1 : isAnc T u v) (h2 : isAnc T v w) : isAnc T u w := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨k2 + k1, ?_⟩
  rw [parentIter_add, hk2, hk1]

private lemma parent_le {t : Nat} (T : RootedTree t) (x : Fin t) : (T.parent x).val ≤ x.val := by
  by_cases hx : x.val = 0
  · have hx0 : x = ⟨0, T.pos⟩ := Fin.ext hx
    rw [hx0, T.root_parent]
  · exact Nat.le_of_lt (T.parent_lt x hx)

private lemma parentIter_le {t : Nat} (T : RootedTree t) (k : Nat) (x : Fin t) :
    (parentIter T k x).val ≤ x.val := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (ih (T.parent x)) (parent_le T x)

private lemma isAnc_le {t : Nat} (T : RootedTree t) {u x : Fin t} (h : isAnc T u x) :
    u.val ≤ x.val := by
  rcases h with ⟨k, rfl⟩
  exact parentIter_le T k x

private lemma isAnc_root {t : Nat} (T : RootedTree t) (x : Fin t) : isAnc T ⟨0, T.pos⟩ x := by
  suffices ∀ m (x : Fin t), x.val ≤ m → isAnc T ⟨0, T.pos⟩ x from this x.val x (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro x hx
    have hx0 : x = ⟨0, T.pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hx)
    rw [hx0]; exact isAnc_refl T _
  | succ m ih =>
    intro x hx
    by_cases hx0 : x.val = 0
    · have : x = ⟨0, T.pos⟩ := Fin.ext hx0
      rw [this]; exact isAnc_refl T _
    · have hlt : (T.parent x).val < x.val := T.parent_lt x hx0
      rcases ih (T.parent x) (by omega) with ⟨k, hk⟩
      exact ⟨k + 1, hk⟩

private lemma isAnc_parent_of_ne {t : Nat} (T : RootedTree t) {u x : Fin t}
    (h : isAnc T u x) (hne : x ≠ u) : isAnc T u (T.parent x) := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero => exact absurd hk hne
  | succ k => exact ⟨k, hk⟩

private lemma isAnc_of_parent {t : Nat} (T : RootedTree t) {u x : Fin t}
    (h : isAnc T u (T.parent x)) : isAnc T u x := by
  rcases h with ⟨k, hk⟩
  exact ⟨k + 1, hk⟩

/-- If `x` is a strict descendant of `u`, then `x` lies in `Sub(c)` for a child `c` of `u`. -/
private lemma exists_child_isAnc {t : Nat} (T : RootedTree t) {u x : Fin t}
    (h : isAnc T u x) (hne : x ≠ u) :
    ∃ c : Fin t, c.val ≠ 0 ∧ T.parent c = u ∧ isAnc T c x := by
  rcases h with ⟨k, hk⟩
  induction k generalizing x with
  | zero => exact absurd hk hne
  | succ k ih =>
    by_cases hpx : T.parent x = u
    · have hx0 : x.val ≠ 0 := by
        intro h0
        have hx' : x = ⟨0, T.pos⟩ := Fin.ext h0
        have hu0 : u.val = 0 := by rw [← hpx, hx', T.root_parent]
        exact hne (Fin.ext (by omega))
      exact ⟨x, hx0, hpx, isAnc_refl T x⟩
    · rcases ih hpx hk with ⟨c, hc0, hpc, hcx⟩
      exact ⟨c, hc0, hpc, isAnc_of_parent T hcx⟩

/-- Every `TreeWalk` avoiding `u` preserves `isAnc T u`. -/
private lemma treeWalk_preserves_isAnc {t : Nat} (T : RootedTree t) (A : Fin t → Bool)
    (u : Fin t) (hu : A u = false) {x y : Fin t} (w : TreeWalk T A x y) :
    isAnc T u x ↔ isAnc T u y := by
  induction w with
  | refl _ => exact Iff.rfl
  | @step a b c ha hab _ ih =>
    have ha_ne : a ≠ u := by intro h; subst h; rw [ha] at hu; exact Bool.noConfusion hu
    have hb_ne : b ≠ u := by
      -- b is the start of the remaining walk, so A b = true
      have hbA : A b = true := by
        cases ‹TreeWalk T A b c› with
        | refl h => exact h
        | step h _ _ => exact h
      intro h; subst h; rw [hbA] at hu; exact Bool.noConfusion hu
    have hstep : isAnc T u a ↔ isAnc T u b := by
      rcases hab with ⟨_, hpa⟩ | ⟨_, hpb⟩
      · subst hpa
        exact ⟨fun h => isAnc_parent_of_ne T h ha_ne, fun h => isAnc_of_parent T h⟩
      · subst hpb
        exact ⟨fun h => isAnc_of_parent T h, fun h => isAnc_parent_of_ne T h hb_ne⟩
    exact hstep.trans ih

/-- Every `TreeWalk` avoiding `u` preserves `isAnc T c` for any child `c` of `u`. -/
private lemma treeWalk_preserves_child_isAnc {t : Nat} (T : RootedTree t) (A : Fin t → Bool)
    (u c : Fin t) (hu : A u = false) (hpc : T.parent c = u) {x y : Fin t} (w : TreeWalk T A x y) :
    isAnc T c x ↔ isAnc T c y := by
  induction w with
  | refl _ => exact Iff.rfl
  | @step a b z ha hab _ ih =>
    have ha_ne : a ≠ u := by intro h; subst h; rw [ha] at hu; exact Bool.noConfusion hu
    have hb_ne : b ≠ u := by
      have hbA : A b = true := by
        cases ‹TreeWalk T A b z› with
        | refl h => exact h
        | step h _ _ => exact h
      intro h; subst h; rw [hbA] at hu; exact Bool.noConfusion hu
    have hstep : isAnc T c a ↔ isAnc T c b := by
      rcases hab with ⟨_, hpa⟩ | ⟨_, hpb⟩
      · subst hpa
        constructor
        · intro hca
          have hac : a ≠ c := by intro h; subst h; exact hb_ne hpc
          exact isAnc_parent_of_ne T hca hac
        · exact isAnc_of_parent T
      · subst hpb
        constructor
        · exact isAnc_of_parent T
        · intro hcb
          have hbc : b ≠ c := by intro h; subst h; exact ha_ne hpc
          exact isAnc_parent_of_ne T hcb hbc
    exact hstep.trans ih

/-! ### Connecting primal walks in `H` to tree ancestry in a GHD -/

private lemma ghd_walk_preserves_isAnc {n m t : Nat} {H : Hypergraph n m} (D : GHD H t)
    (u : Fin t) (S : Fin n → Bool) (hdisj : ∀ v : Fin n, S v = true → D.bag u v = false)
    {v1 v2 : Fin n} (w : WalkIn H S v1 v2) :
    ∀ x1 x2 : Fin t, D.bag x1 v1 = true → D.bag x2 v2 = true →
      (isAnc D.T u x1 ↔ isAnc D.T u x2) := by
  induction w with
  | @refl v hv =>
    intro x1 x2 hx1 hx2
    have hwalk := (D.running_intersection v).2 x1 x2 hx1 hx2
    exact treeWalk_preserves_isAnc D.T (fun x => D.bag x v) u (hdisj v hv) hwalk
  | @step a b c ha hab hbc ih =>
    intro x1 x2 hx1 hx2
    rcases hab with ⟨e, hea, heb⟩
    rcases D.edge_covered e with ⟨xe, hxe⟩
    have hxea : D.bag xe a = true := hxe a hea
    have hxeb : D.bag xe b = true := hxe b heb
    have h1 := treeWalk_preserves_isAnc D.T (fun x => D.bag x a) u (hdisj a ha)
      ((D.running_intersection a).2 x1 xe hx1 hxea)
    exact h1.trans (ih xe x2 hxeb hx2)

private lemma ghd_walk_preserves_child_isAnc {n m t : Nat} {H : Hypergraph n m} (D : GHD H t)
    (u c : Fin t) (hpc : D.T.parent c = u)
    (S : Fin n → Bool) (hdisj : ∀ v : Fin n, S v = true → D.bag u v = false)
    {v1 v2 : Fin n} (w : WalkIn H S v1 v2) :
    ∀ x1 x2 : Fin t, D.bag x1 v1 = true → D.bag x2 v2 = true →
      (isAnc D.T c x1 ↔ isAnc D.T c x2) := by
  induction w with
  | @refl v hv =>
    intro x1 x2 hx1 hx2
    have hwalk := (D.running_intersection v).2 x1 x2 hx1 hx2
    exact treeWalk_preserves_child_isAnc D.T (fun x => D.bag x v) u c (hdisj v hv) hpc hwalk
  | @step a b z ha hab hbz ih =>
    intro x1 x2 hx1 hx2
    rcases hab with ⟨e, hea, heb⟩
    rcases D.edge_covered e with ⟨xe, hxe⟩
    have hxea : D.bag xe a = true := hxe a hea
    have hxeb : D.bag xe b = true := hxe b heb
    have h1 := treeWalk_preserves_child_isAnc D.T (fun x => D.bag x a) u c (hdisj a ha) hpc
      ((D.running_intersection a).2 x1 xe hx1 hxea)
    exact h1.trans (ih xe x2 hxeb hx2)

/-! ### Part 1: Hypergraph Bramble Obstruction Theorem -/

private lemma part1 {n m r t k : Nat} {H : Hypergraph n m} (B : HBramble H r) (D : GHD H t)
    (hord : BrambleOrderGt B k) : ¬ D.widthBound k := by
  intro hwidth
  -- Helper: if B.elem i is disjoint from D.bag u, and some vertex of B.elem i appears in Sub(u),
  -- then ALL vertices of B.elem i appear in Sub(c) for some child c of u.
  -- Prove by descending induction on `t - u.val` that no `u` can have a bramble element disjoint
  -- from `D.bag u` with a bag-occurrence in `Sub(u)`... wait: we prove:
  -- For every `u : Fin t`, if `∃ i, (∀ v, B.elem i v = true → D.bag u v = false) ∧
  --   (∃ v x, B.elem i v = true ∧ D.bag x v = true ∧ isAnc D.T u x)`, then False!
  -- Wait: for `u = 0`, ANY `i` disjoint from `D.bag 0` has ALL bag-occurrences in `Sub(0)`!
  -- Let's prove by strong induction on `d = t - u.val`:
  -- For all `u : Fin t`, `t - u.val ≤ d →
  --   (∀ i, (∀ v, B.elem i v = true → D.bag u v = false) →
  --     ∀ v x, B.elem i v = true → D.bag x v = true → isAnc D.T u x) → False`.
  suffices ∀ d (u : Fin t), t - u.val ≤ d →
      (∀ i : Fin r, (∀ v : Fin n, B.elem i v = true → D.bag u v = false) →
        ∀ v : Fin n, ∀ x : Fin t, B.elem i v = true → D.bag x v = true → isAnc D.T u x) → False by
    refine this t ⟨0, D.T.pos⟩ (Nat.sub_le t 0) (fun _ _ _ x _ _ => isAnc_root D.T x)
  intro d
  induction d with
  | zero =>
    intro u hu _
    have := u.isLt; omega
  | succ d ih =>
    intro u hu hsub
    -- Since (D.cover u).length ≤ k, there is some i0 with ¬ Hits H (D.cover u) (B.elem i0).
    rcases hord (D.cover u) (hwidth u) with ⟨i0, hi0⟩
    have hdisj0 : ∀ v : Fin n, B.elem i0 v = true → D.bag u v = false := by
      intro v hv
      cases hbag : D.bag u v with
      | false => rfl
      | true =>
        exfalso
        exact hi0 ⟨v, hv, D.bag_covered u v hbag⟩
    rcases (B.conn i0).1 with ⟨v0, hv0⟩
    rcases (D.running_intersection v0).1 with ⟨x0, hx0⟩
    have hanc0 : isAnc D.T u x0 := hsub i0 hdisj0 v0 x0 hv0 hx0
    have hne0 : x0 ≠ u := by
      intro heq; subst heq
      have := hdisj0 v0 hv0
      dsimp only at hx0; rw [hx0] at this; exact Bool.noConfusion this
    rcases exists_child_isAnc D.T hanc0 hne0 with ⟨c, hc0, hpc, hcx0⟩
    have huc_lt : u.val < c.val := by rw [← hpc]; exact D.T.parent_lt c hc0
    -- Every vertex of B.elem i0 has all its bag-occurrences in Sub(c).
    have hi0_in_c : ∀ v : Fin n, ∀ x : Fin t, B.elem i0 v = true → D.bag x v = true →
        isAnc D.T c x := by
      intro v x hv hx
      have hw := (B.conn i0).2 v0 v hv0 hv
      exact (ghd_walk_preserves_child_isAnc D u c hpc (B.elem i0) hdisj0 hw x0 x hx0 hx).mp hcx0
    -- Now apply IH to `c`! We show every `j` disjoint from `D.bag c` has all bag-occurrences in `Sub(c)`.
    refine ih c (by omega) (fun j hdisjj vj xj hvj hxj => ?_)
    -- B.elem i0 and B.elem j touch!
    rcases B.touch i0 j with ⟨vt, hvt0, hvtj⟩ | ⟨va, vb, hva0, hvbj, e, hea, heb⟩
    · rcases (D.running_intersection vt).1 with ⟨xt, hxt⟩
      have hcxt : isAnc D.T c xt := hi0_in_c vt xt hvt0 hxt
      have hw := (B.conn j).2 vt vj hvtj hvj
      exact (ghd_walk_preserves_isAnc D c (B.elem j) hdisjj hw xt xj hxt hxj).mp hcxt
    · rcases D.edge_covered e with ⟨xe, hxe⟩
      have hxea : D.bag xe va = true := hxe va hea
      have hxeb : D.bag xe vb = true := hxe vb heb
      have hcxe : isAnc D.T c xe := hi0_in_c va xe hva0 hxea
      have hw := (B.conn j).2 vb vj hvbj hvj
      exact (ghd_walk_preserves_isAnc D c (B.elem j) hdisjj hw xe xj hxeb hxj).mp hcxe

/-! ### `sumFin` and `weightSum` helpers -/

private lemma sumFin_le_sumFin {n : Nat} (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    exact Nat.add_le_add (ih _ _ fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (h ⟨n, Nat.lt_succ_self n⟩)

private lemma sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

private lemma weightSum_le_of_imp {n : Nat} (w : Fin n → Nat) (A B : Fin n → Bool)
    (h : ∀ v, A v = true → B v = true) : weightSum w A ≤ weightSum w B := by
  apply sumFin_le_sumFin
  intro v
  cases hA : A v with
  | false => exact Nat.zero_le _
  | true => rw [h v hA]

private lemma weightSum_add_le_of_disj {n : Nat} (w : Fin n → Nat) (A B : Fin n → Bool)
    (h : ∀ v, A v = true → B v = true → False) :
    weightSum w A + weightSum w B ≤ sumFin w := by
  unfold weightSum
  rw [← sumFin_add]
  apply sumFin_le_sumFin
  intro v
  cases hA : A v with
  | false =>
    cases hB : B v <;> simp
  | true =>
    cases hB : B v with
    | false => simp
    | true => exfalso; exact h v hA hB

private lemma weightSum_all_true {n : Nat} (w : Fin n → Nat) :
    weightSum w (fun _ => true) = sumFin w := by
  unfold weightSum
  simp

/-! ### Part 2: Balanced Hyperedge Separator Theorem -/

private lemma part2 {n m t k : Nat} {H : Hypergraph n m} (D : GHD H t)
    (hwidth : D.widthBound k) (w : Fin n → Nat) :
    ∃ L : List (Fin m), L.length ≤ k ∧
      ∀ C : Fin n → Bool, IsConnected H C →
        (∀ v : Fin n, C v = true → ¬ EdgeCoverSet H L v) →
        2 * weightSum w C ≤ sumFin w := by
  classical
  -- For each node u, define the indicator of vertices whose entire bag-subtree lies in Sub(u).
  let subVert : Fin t → Fin n → Bool := fun u v =>
    decide (∀ x : Fin t, D.bag x v = true → isAnc D.T u x)
  let subW : Fin t → Nat := fun u => weightSum w (subVert u)
  -- If sumFin w = 0, take L = [].
  by_cases hw0 : sumFin w = 0
  · refine ⟨[], Nat.zero_le k, fun C _ _ => ?_⟩
    have hle : weightSum w C ≤ sumFin w := by
      rw [← weightSum_all_true w]
      exact weightSum_le_of_imp w C (fun _ => true) (fun _ _ => rfl)
    omega
  -- Otherwise 2 * subW 0 = 2 * sumFin w > sumFin w.
  -- Walk down from u = 0 to a node u with 2 * subW u > sumFin w and all children c having 2 * subW c ≤ sumFin w.
  have hwalk : ∀ d (u : Fin t), t - u.val ≤ d → sumFin w < 2 * subW u →
      ∃ u' : Fin t, sumFin w < 2 * subW u' ∧
        ∀ c : Fin t, c.val ≠ 0 → D.T.parent c = u' → 2 * subW c ≤ sumFin w := by
    intro d
    induction d with
    | zero =>
      intro u hu _
      have := u.isLt; omega
    | succ d ih =>
      intro u hu hgt
      by_cases hex : ∃ c : Fin t, c.val ≠ 0 ∧ D.T.parent c = u ∧ sumFin w < 2 * subW c
      · rcases hex with ⟨c, hc0, hpc, hgtc⟩
        have huc : u.val < c.val := by rw [← hpc]; exact D.T.parent_lt c hc0
        exact ih c (by omega) hgtc
      · refine ⟨u, hgt, fun c hc0 hpc => ?_⟩
        by_contra hlt
        exact hex ⟨c, hc0, hpc, by omega⟩
  have hsub0 : subW ⟨0, D.T.pos⟩ = sumFin w := by
    have heq : subVert ⟨0, D.T.pos⟩ = fun _ => true := by
      funext v
      simp [subVert, isAnc_root]
    show weightSum w (subVert ⟨0, D.T.pos⟩) = sumFin w
    rw [heq, weightSum_all_true]
  rcases hwalk t ⟨0, D.T.pos⟩ (Nat.sub_le t 0) (by rw [hsub0]; omega) with ⟨u, hu_gt, hu_ch⟩
  refine ⟨D.cover u, hwidth u, fun C hC hCdisj => ?_⟩
  have hdisj : ∀ v : Fin n, C v = true → D.bag u v = false := by
    intro v hv
    cases hbag : D.bag u v with
    | false => rfl
    | true => exact absurd (D.bag_covered u v hbag) (hCdisj v hv)
  rcases hC.1 with ⟨v0, hv0⟩
  rcases (D.running_intersection v0).1 with ⟨x0, hx0⟩
  by_cases hanc0 : isAnc D.T u x0
  · have hne0 : x0 ≠ u := by
      intro heq; subst heq
      have := hdisj v0 hv0; dsimp only at hx0; rw [hx0] at this; exact Bool.noConfusion this
    rcases exists_child_isAnc D.T hanc0 hne0 with ⟨c, hc0, hpc, hcx0⟩
    have hC_sub : ∀ v : Fin n, C v = true → subVert c v = true := by
      intro v hv
      simp only [subVert, decide_eq_true_eq]
      intro x hx
      have hw := hC.2 v0 v hv0 hv
      exact (ghd_walk_preserves_child_isAnc D u c hpc C hdisj hw x0 x hx0 hx).mp hcx0
    have hle : weightSum w C ≤ subW c := weightSum_le_of_imp w C (subVert c) hC_sub
    have hch := hu_ch c hc0 hpc
    omega
  · -- C is disjoint from subVert u!
    have hC_disj_sub : ∀ v : Fin n, C v = true → subVert u v = true → False := by
      intro v hv hsubv
      simp only [subVert, decide_eq_true_eq] at hsubv
      rcases (D.running_intersection v).1 with ⟨xv, hxv⟩
      have hancv : isAnc D.T u xv := hsubv xv hxv
      have hw := hC.2 v0 v hv0 hv
      have := (ghd_walk_preserves_isAnc D u C hdisj hw x0 xv hx0 hxv).mpr hancv
      exact hanc0 this
    have hadd := weightSum_add_le_of_disj w C (subVert u) hC_disj_sub
    change weightSum w C + subW u ≤ sumFin w at hadd
    omega

/-! ### Part 3: Exact Generalized Hypertree Width of `K_n` -/

private lemma part3 (n : Nat) (hn : 1 ≤ n) :
    (∀ k : Nat, 2 * k < n →
      (∃ B : HBramble (completeHypergraph n) n, BrambleOrderGt B k) ∧
      (∀ {t : Nat} (D : GHD (completeHypergraph n) t), ¬ D.widthBound k)) ∧
    (∃ D : GHD (completeHypergraph n) 1, D.widthBound ((n + 1) / 2)) := by
  constructor
  · intro k hk
    let B : HBramble (completeHypergraph n) n :=
      { pos := hn
        elem := fun i v => decide (v = i)
        conn := fun i => ⟨⟨i, by simp⟩, fun u v hu hv => by
          simp only [decide_eq_true_eq] at hu hv
          subst hu; subst hv
          exact WalkIn.refl (by simp)⟩
        touch := fun i j => by
          right
          refine ⟨i, j, by simp, by simp, ⟨i.val * n + j.val, ?_⟩, ?_, ?_⟩
          · have hi := i.isLt; have hj := j.isLt
            calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj _
              _ = (i.val + 1) * n := by rw [Nat.succ_mul]
              _ ≤ n * n := Nat.mul_le_mul_right n hi
          · simp only [completeHypergraph, decide_eq_true_eq]
            left
            have hj := j.isLt
            rw [Nat.mul_comm _ _, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
          · simp only [completeHypergraph, decide_eq_true_eq]
            right
            have hj := j.isLt
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj] }
    have hord : BrambleOrderGt B k := by
      intro L hL
      -- The set of vertices covered by L has cardinality ≤ 2 * L.length ≤ 2 * k < n.
      let edgeVerts : Fin (n * n) → Finset (Fin n) := fun e =>
        (if h1 : e.val / n < n then {⟨e.val / n, h1⟩} else ∅) ∪
        (if h2 : e.val % n < n then {⟨e.val % n, h2⟩} else ∅)
      have hEVcard : ∀ e, (edgeVerts e).card ≤ 2 := by
        intro e
        have h1 : (if h1 : e.val / n < n then ({⟨e.val / n, h1⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have h2 : (if h2 : e.val % n < n then ({⟨e.val % n, h2⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have hu := Finset.card_union_le
          (if h1 : e.val / n < n then ({⟨e.val / n, h1⟩} : Finset (Fin n)) else ∅)
          (if h2 : e.val % n < n then ({⟨e.val % n, h2⟩} : Finset (Fin n)) else ∅)
        change ((if h1 : e.val / n < n then ({⟨e.val / n, h1⟩} : Finset (Fin n)) else ∅) ∪
          (if h2 : e.val % n < n then ({⟨e.val % n, h2⟩} : Finset (Fin n)) else ∅)).card ≤ 2
        omega
      let S : Finset (Fin n) := L.foldr (fun e acc => edgeVerts e ∪ acc) ∅
      have hScard : ∀ (L' : List (Fin (n * n))),
          (L'.foldr (fun e acc => edgeVerts e ∪ acc) ∅).card ≤ 2 * L'.length := by
        intro L'
        induction L' with
        | nil => simp
        | cons e es ih =>
          simp only [List.foldr_cons, List.length_cons]
          have := Finset.card_union_le (edgeVerts e) (es.foldr (fun e acc => edgeVerts e ∪ acc) ∅)
          have := hEVcard e
          omega
      have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_fin]
        exact Nat.lt_of_le_of_lt (hScard L) (by omega)
      have hne : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.mpr (fun hsub => by
        have := Finset.card_le_card hsub; omega)
      rcases hne with ⟨i, hi⟩
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      refine ⟨i, fun ⟨v, hv, e, heL, hev⟩ => ?_⟩
      simp only [B, decide_eq_true_eq] at hv
      subst hv
      apply hiS
      have hmem : ∀ (L' : List (Fin (n * n))), e ∈ L' →
          v ∈ L'.foldr (fun e acc => edgeVerts e ∪ acc) ∅ := by
        intro L' heL'
        induction L' with
        | nil => cases heL'
        | cons e' es ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp heL' with rfl | hmem_es
          · apply Finset.mem_union_left
            simp only [completeHypergraph, decide_eq_true_eq] at hev
            simp only [edgeVerts]
            rcases hev with h1 | h2
            · apply Finset.mem_union_left
              have hlt1 : e.val / n < n := h1 ▸ v.isLt
              rw [dif_pos hlt1]
              exact Finset.mem_singleton.mpr (Fin.ext h1)
            · apply Finset.mem_union_right
              have hlt2 : e.val % n < n := h2 ▸ v.isLt
              rw [dif_pos hlt2]
              exact Finset.mem_singleton.mpr (Fin.ext h2)
          · exact Finset.mem_union_right _ (ih hmem_es)
      exact hmem L heL
    exact ⟨⟨B, hord⟩, fun D => part1 B D hord⟩
  · -- Upper bound: 1-node GHD of width (n + 1) / 2.
    let m := (n + 1) / 2
    let edges : List (Fin (n * n)) := (List.range m).map (fun j =>
      let a := min (2 * j) (n - 1)
      let b := min (2 * j + 1) (n - 1)
      ⟨a * n + b, by
        have ha : a < n := by omega
        have hb : b < n := by omega
        calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
          _ = (a + 1) * n := by rw [Nat.succ_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n ha⟩)
    let T1 : RootedTree 1 :=
      { pos := Nat.zero_lt_one
        parent := fun _ => ⟨0, Nat.zero_lt_one⟩
        root_parent := rfl
        parent_lt := fun i hi => by have := i.isLt; omega }
    let D : GHD (completeHypergraph n) 1 :=
      { T := T1
        bag := fun _ _ => true
        cover := fun _ => edges
        bag_covered := fun _ v _ => by
          let j := v.val / 2
          have hj : j < m := by omega
          refine ⟨⟨min (2 * j) (n - 1) * n + min (2 * j + 1) (n - 1), ?_⟩, ?_, ?_⟩
          · have ha : min (2 * j) (n - 1) < n := by omega
            have hb : min (2 * j + 1) (n - 1) < n := by omega
            calc min (2 * j) (n - 1) * n + min (2 * j + 1) (n - 1)
                < min (2 * j) (n - 1) * n + n := Nat.add_lt_add_left hb _
              _ = (min (2 * j) (n - 1) + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ n * n := Nat.mul_le_mul_right n ha
          · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
          · simp only [completeHypergraph, decide_eq_true_eq]
            have ha : min (2 * j) (n - 1) = 2 * j := by omega
            have hb : min (2 * j + 1) (n - 1) < n := by omega
            rw [Nat.mul_comm _ _, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
            by_cases heven : v.val % 2 = 0
            · left; omega
            · right; omega
        edge_covered := fun _ => ⟨⟨0, Nat.zero_lt_one⟩, fun _ _ => rfl⟩
        running_intersection := fun _ => ⟨⟨⟨0, Nat.zero_lt_one⟩, rfl⟩, fun x y _ _ => by
          have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          have hy : y = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          subst hx; subst hy
          exact TreeWalk.refl rfl⟩ }
    refine ⟨D, fun _ => ?_⟩
    show edges.length ≤ m
    simp [edges]

/-! ### Part 4: Grid Obstruction Theorem via Cross Brambles -/

private lemma grid_horiz_adj (g r c : Nat) (hr : r < g) (hc : c + 1 < g) :
    PrimalAdj (gridHypergraph g)
      ⟨r * g + c, by
        calc r * g + c < r * g + g := Nat.add_lt_add_left (by omega) _
          _ = (r + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr⟩
      ⟨r * g + (c + 1), by
        calc r * g + (c + 1) < r * g + g := Nat.add_lt_add_left hc _
          _ = (r + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ := by
  have hg : 0 < g := by omega
  have he : r * g + c < g * g := by
    calc r * g + c < r * g + g := Nat.add_lt_add_left (by omega) _
      _ = (r + 1) * g := by rw [Nat.succ_mul]
      _ ≤ g * g := Nat.mul_le_mul_right g hr
  refine ⟨⟨r * g + c, by omega⟩, ?_, ?_⟩
  · simp only [gridHypergraph, he, ↓reduceIte]
    have hdiv : (r * g + c) / g = r := by
      rw [Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (r * g + c) % g = c := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod, if_pos hc]; simp
  · simp only [gridHypergraph, he, ↓reduceIte]
    have hdiv : (r * g + c) / g = r := by
      rw [Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (r * g + c) % g = c := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod, if_pos hc]; simp

private lemma grid_vert_adj (g r c : Nat) (hr : r + 1 < g) (hc : c < g) :
    PrimalAdj (gridHypergraph g)
      ⟨r * g + c, by
        calc r * g + c < r * g + g := Nat.add_lt_add_left hc _
          _ = (r + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g (by omega)⟩
      ⟨(r + 1) * g + c, by
        calc (r + 1) * g + c < (r + 1) * g + g := Nat.add_lt_add_left hc _
          _ = (r + 2) * g := by rw [← Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ := by
  have hg : 0 < g := by omega
  have he' : r * g + c < g * g := by
    calc r * g + c < r * g + g := Nat.add_lt_add_left hc _
      _ = (r + 1) * g := by rw [Nat.succ_mul]
      _ ≤ g * g := Nat.mul_le_mul_right g (by omega)
  refine ⟨⟨g * g + (r * g + c), by omega⟩, ?_, ?_⟩
  · simp only [gridHypergraph]
    have hnot : ¬ (g * g + (r * g + c) < g * g) := by omega
    rw [if_neg hnot, Nat.add_sub_cancel_left]
    have hdiv : (r * g + c) / g = r := by
      rw [Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt hc, Nat.add_zero]
    have hmod : (r * g + c) % g = c := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    rw [hdiv, hmod, if_pos hr]; simp
  · simp only [gridHypergraph]
    have hnot : ¬ (g * g + (r * g + c) < g * g) := by omega
    rw [if_neg hnot, Nat.add_sub_cancel_left]
    have hdiv : (r * g + c) / g = r := by
      rw [Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt hc, Nat.add_zero]
    have hmod : (r * g + c) % g = c := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    rw [hdiv, hmod, if_pos hr]; simp

private lemma walkIn_symm {n m : Nat} {H : Hypergraph n m} {S : Fin n → Bool}
    {u v : Fin n} (w : WalkIn H S u v) : WalkIn H S v u := by
  have htrans : ∀ {a b c : Fin n}, WalkIn H S a b → WalkIn H S b c → WalkIn H S a c := by
    intro a b c w1 w2
    induction w1 with
    | refl _ => exact w2
    | step h ha _ ih => exact WalkIn.step h ha (ih w2)
  induction w with
  | refl h => exact WalkIn.refl h
  | @step a b c ha hab hbc ih =>
    have hb : S b = true := by
      cases hbc with
      | refl h => exact h
      | step h _ _ => exact h
    have hba : PrimalAdj H b a := by
      rcases hab with ⟨e, h1, h2⟩; exact ⟨e, h2, h1⟩
    exact htrans ih (WalkIn.step hb hba (WalkIn.refl ha))

private lemma walkIn_trans {n m : Nat} {H : Hypergraph n m} {S : Fin n → Bool}
    {a b c : Fin n} (w1 : WalkIn H S a b) (w2 : WalkIn H S b c) : WalkIn H S a c := by
  induction w1 with
  | refl _ => exact w2
  | step h ha _ ih => exact WalkIn.step h ha (ih w2)

private lemma grid_row_walk (g r : Nat) (hr : r < g) (S : Fin (g * g) → Bool)
    (hS : ∀ c (hc : c < g), S ⟨r * g + c, by
      calc r * g + c < r * g + g := Nat.add_lt_add_left hc _
        _ = (r + 1) * g := by rw [Nat.succ_mul]
        _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ = true)
    (c1 c2 : Nat) (hc1 : c1 < g) (hc2 : c2 < g) :
    WalkIn (gridHypergraph g) S
      ⟨r * g + c1, by
        calc r * g + c1 < r * g + g := Nat.add_lt_add_left hc1 _
          _ = (r + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr⟩
      ⟨r * g + c2, by
        calc r * g + c2 < r * g + g := Nat.add_lt_add_left hc2 _
          _ = (r + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ := by
  have hle : ∀ d c1 (hc1 : c1 < g) (hc2 : c1 + d < g),
      WalkIn (gridHypergraph g) S
        ⟨r * g + c1, by
          calc r * g + c1 < r * g + g := Nat.add_lt_add_left hc1 _
            _ = (r + 1) * g := by rw [Nat.succ_mul]
            _ ≤ g * g := Nat.mul_le_mul_right g hr⟩
        ⟨r * g + (c1 + d), by
          calc r * g + (c1 + d) < r * g + g := Nat.add_lt_add_left hc2 _
            _ = (r + 1) * g := by rw [Nat.succ_mul]
            _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ := by
    intro d
    induction d with
    | zero => intro c1 hc1 _; exact WalkIn.refl (hS c1 hc1)
    | succ d ih =>
      intro c1 hc1 hc2
      have h1 : c1 + 1 < g := by omega
      have hadj := grid_horiz_adj g r c1 hr h1
      have hstep := ih (c1 + 1) h1 (by omega)
      have heq : (⟨r * g + (c1 + 1 + d), by
          calc r * g + (c1 + 1 + d) < r * g + g := Nat.add_lt_add_left (by omega) _
            _ = (r + 1) * g := by rw [Nat.succ_mul]
            _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ : Fin (g * g)) =
        ⟨r * g + (c1 + (d + 1)), by
          calc r * g + (c1 + (d + 1)) < r * g + g := Nat.add_lt_add_left hc2 _
            _ = (r + 1) * g := by rw [Nat.succ_mul]
            _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hstep
      exact WalkIn.step (hS c1 hc1) hadj hstep
  by_cases h : c1 ≤ c2
  · have := hle (c2 - c1) c1 hc1 (by omega)
    have heq : (⟨r * g + (c1 + (c2 - c1)), by
        calc r * g + (c1 + (c2 - c1)) < r * g + g := Nat.add_lt_add_left (by omega) _
          _ = (r + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ : Fin (g * g)) =
      ⟨r * g + c2, by
        calc r * g + c2 < r * g + g := Nat.add_lt_add_left hc2 _
          _ = (r + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ := Fin.ext (by dsimp only; omega)
    rwa [heq] at this
  · have := hle (c1 - c2) c2 hc2 (by omega)
    have heq : (⟨r * g + (c2 + (c1 - c2)), by
        calc r * g + (c2 + (c1 - c2)) < r * g + g := Nat.add_lt_add_left (by omega) _
          _ = (r + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ : Fin (g * g)) =
      ⟨r * g + c1, by
        calc r * g + c1 < r * g + g := Nat.add_lt_add_left hc1 _
          _ = (r + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at this
    exact walkIn_symm this

private lemma grid_col_walk (g c : Nat) (hc : c < g) (S : Fin (g * g) → Bool)
    (hS : ∀ r (hr : r < g), S ⟨r * g + c, by
      calc r * g + c < r * g + g := Nat.add_lt_add_left hc _
        _ = (r + 1) * g := by rw [Nat.succ_mul]
        _ ≤ g * g := Nat.mul_le_mul_right g hr⟩ = true)
    (r1 r2 : Nat) (hr1 : r1 < g) (hr2 : r2 < g) :
    WalkIn (gridHypergraph g) S
      ⟨r1 * g + c, by
        calc r1 * g + c < r1 * g + g := Nat.add_lt_add_left hc _
          _ = (r1 + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr1⟩
      ⟨r2 * g + c, by
        calc r2 * g + c < r2 * g + g := Nat.add_lt_add_left hc _
          _ = (r2 + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr2⟩ := by
  have hle : ∀ d r1 (hr1 : r1 < g) (hr2 : r1 + d < g),
      WalkIn (gridHypergraph g) S
        ⟨r1 * g + c, by
          calc r1 * g + c < r1 * g + g := Nat.add_lt_add_left hc _
            _ = (r1 + 1) * g := by rw [Nat.succ_mul]
            _ ≤ g * g := Nat.mul_le_mul_right g hr1⟩
        ⟨(r1 + d) * g + c, by
          calc (r1 + d) * g + c < (r1 + d) * g + g := Nat.add_lt_add_left hc _
            _ = (r1 + d + 1) * g := by rw [Nat.succ_mul]
            _ ≤ g * g := Nat.mul_le_mul_right g hr2⟩ := by
    intro d
    induction d with
    | zero => intro r1 hr1 _; exact WalkIn.refl (hS r1 hr1)
    | succ d ih =>
      intro r1 hr1 hr2
      have h1 : r1 + 1 < g := by omega
      have hadj := grid_vert_adj g r1 c h1 hc
      have hstep := ih (r1 + 1) h1 (by omega)
      have heq : (⟨(r1 + 1 + d) * g + c, by
          calc (r1 + 1 + d) * g + c < (r1 + 1 + d) * g + g := Nat.add_lt_add_left hc _
            _ = (r1 + 1 + d + 1) * g := by rw [Nat.succ_mul]
            _ ≤ g * g := Nat.mul_le_mul_right g (by omega)⟩ : Fin (g * g)) =
        ⟨(r1 + (d + 1)) * g + c, by
          calc (r1 + (d + 1)) * g + c < (r1 + (d + 1)) * g + g := Nat.add_lt_add_left hc _
            _ = (r1 + (d + 1) + 1) * g := by rw [Nat.succ_mul]
            _ ≤ g * g := Nat.mul_le_mul_right g hr2⟩ := Fin.ext (by
        have : r1 + 1 + d = r1 + (d + 1) := by omega
        dsimp only; rw [this])
      rw [heq] at hstep
      exact WalkIn.step (hS r1 hr1) hadj hstep
  by_cases h : r1 ≤ r2
  · have := hle (r2 - r1) r1 hr1 (by omega)
    have heq : (⟨(r1 + (r2 - r1)) * g + c, by
        calc (r1 + (r2 - r1)) * g + c < (r1 + (r2 - r1)) * g + g := Nat.add_lt_add_left hc _
          _ = (r1 + (r2 - r1) + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g (by omega)⟩ : Fin (g * g)) =
      ⟨r2 * g + c, by
        calc r2 * g + c < r2 * g + g := Nat.add_lt_add_left hc _
          _ = (r2 + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr2⟩ := Fin.ext (by
      have : r1 + (r2 - r1) = r2 := by omega
      dsimp only; rw [this])
    rwa [heq] at this
  · have := hle (r1 - r2) r2 hr2 (by omega)
    have heq : (⟨(r2 + (r1 - r2)) * g + c, by
        calc (r2 + (r1 - r2)) * g + c < (r2 + (r1 - r2)) * g + g := Nat.add_lt_add_left hc _
          _ = (r2 + (r1 - r2) + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g (by omega)⟩ : Fin (g * g)) =
      ⟨r1 * g + c, by
        calc r1 * g + c < r1 * g + g := Nat.add_lt_add_left hc _
          _ = (r1 + 1) * g := by rw [Nat.succ_mul]
          _ ≤ g * g := Nat.mul_le_mul_right g hr1⟩ := Fin.ext (by
      have : r2 + (r1 - r2) = r1 := by omega
      dsimp only; rw [this])
    rw [heq] at this
    exact walkIn_symm this

private lemma part4 (g : Nat) (hg : 1 ≤ g) (k : Nat) (hk : 2 * k < g) :
    (∃ B : HBramble (gridHypergraph g) (g * g), BrambleOrderGt B k) ∧
    (∀ {t : Nat} (D : GHD (gridHypergraph g) t), ¬ D.widthBound k) := by
  have hg2 : 0 < g * g := Nat.mul_pos hg hg
  let cross : Fin (g * g) → Fin (g * g) → Bool := fun i v =>
    decide (v.val / g = i.val / g ∨ v.val % g = i.val % g)
  let B : HBramble (gridHypergraph g) (g * g) :=
    { pos := hg2
      elem := cross
      conn := fun i => by
        refine ⟨⟨i, by simp [cross]⟩, fun u v hu hv => ?_⟩
        -- Walk u → i → v!
        have hto_i : ∀ x : Fin (g * g), cross i x = true → WalkIn (gridHypergraph g) (cross i) x i := by
          intro x hx
          simp only [cross, decide_eq_true_eq] at hx
          have hi_r : i.val / g < g := Nat.div_lt_of_lt_mul i.isLt
          have hi_c : i.val % g < g := Nat.mod_lt _ hg
          have hx_r : x.val / g < g := Nat.div_lt_of_lt_mul x.isLt
          have hx_c : x.val % g < g := Nat.mod_lt _ hg
          rcases hx with hr | hc
          · have hw := grid_row_walk g (i.val / g) hi_r (cross i) (fun c hc => by
              simp only [cross, decide_eq_true_eq]; left
              rw [Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt hc, Nat.add_zero])
              (x.val % g) (i.val % g) hx_c hi_c
            have hx_eq : (⟨i.val / g * g + x.val % g, by
                calc i.val / g * g + x.val % g < i.val / g * g + g := Nat.add_lt_add_left hx_c _
                  _ = (i.val / g + 1) * g := by rw [Nat.succ_mul]
                  _ ≤ g * g := Nat.mul_le_mul_right g hi_r⟩ : Fin (g * g)) = x := by
              apply Fin.ext; dsimp only; rw [← hr, Nat.mul_comm]; exact Nat.div_add_mod x.val g
            have hi_eq : (⟨i.val / g * g + i.val % g, by
                calc i.val / g * g + i.val % g < i.val / g * g + g := Nat.add_lt_add_left hi_c _
                  _ = (i.val / g + 1) * g := by rw [Nat.succ_mul]
                  _ ≤ g * g := Nat.mul_le_mul_right g hi_r⟩ : Fin (g * g)) = i := by
              apply Fin.ext; dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod i.val g
            rwa [hx_eq, hi_eq] at hw
          · have hw := grid_col_walk g (i.val % g) hi_c (cross i) (fun r hr => by
              simp only [cross, decide_eq_true_eq]; right
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi_c])
              (x.val / g) (i.val / g) hx_r hi_r
            have hx_eq : (⟨x.val / g * g + i.val % g, by
                calc x.val / g * g + i.val % g < x.val / g * g + g := Nat.add_lt_add_left hi_c _
                  _ = (x.val / g + 1) * g := by rw [Nat.succ_mul]
                  _ ≤ g * g := Nat.mul_le_mul_right g hx_r⟩ : Fin (g * g)) = x := by
              apply Fin.ext; dsimp only; rw [← hc, Nat.mul_comm]; exact Nat.div_add_mod x.val g
            have hi_eq : (⟨i.val / g * g + i.val % g, by
                calc i.val / g * g + i.val % g < i.val / g * g + g := Nat.add_lt_add_left hi_c _
                  _ = (i.val / g + 1) * g := by rw [Nat.succ_mul]
                  _ ≤ g * g := Nat.mul_le_mul_right g hi_r⟩ : Fin (g * g)) = i := by
              apply Fin.ext; dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod i.val g
            rwa [hx_eq, hi_eq] at hw
        exact walkIn_trans (hto_i u hu) (walkIn_symm (hto_i v hv))
      touch := fun i j => by
        left
        have hi_r : i.val / g < g := Nat.div_lt_of_lt_mul i.isLt
        have hj_c : j.val % g < g := Nat.mod_lt _ hg
        refine ⟨⟨i.val / g * g + j.val % g, by
          calc i.val / g * g + j.val % g < i.val / g * g + g := Nat.add_lt_add_left hj_c _
            _ = (i.val / g + 1) * g := by rw [Nat.succ_mul]
            _ ≤ g * g := Nat.mul_le_mul_right g hi_r⟩, ?_, ?_⟩
        · simp only [cross, decide_eq_true_eq]; left
          rw [Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt hj_c, Nat.add_zero]
        · simp only [cross, decide_eq_true_eq]; right
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj_c] }
  have hord : BrambleOrderGt B k := by
    intro L hL
    -- Each edge e covers at most 2 vertices, so at most 2 rows and at most 2 columns.
    let edgeRows : Fin (2 * (g * g)) → Finset (Fin g) := fun e =>
      if e.val < g * g then
        if h : e.val / g < g then {⟨e.val / g, h⟩} else ∅
      else
        let r := (e.val - g * g) / g
        (if h1 : r < g then {⟨r, h1⟩} else ∅) ∪
        (if h2 : r + 1 < g then {⟨r + 1, h2⟩} else ∅)
    let edgeCols : Fin (2 * (g * g)) → Finset (Fin g) := fun e =>
      if e.val < g * g then
        let c := e.val % g
        (if h1 : c < g then {⟨c, h1⟩} else ∅) ∪
        (if h2 : c + 1 < g then {⟨c + 1, h2⟩} else ∅)
      else
        let c := (e.val - g * g) % g
        if h : c < g then {⟨c, h⟩} else ∅
    have hRcard : ∀ e, (edgeRows e).card ≤ 2 := by
      intro e; simp only [edgeRows]
      split_ifs <;> try simp
      all_goals
        have h1 : (if h1 : (e.val - g * g) / g < g then ({⟨(e.val - g * g) / g, h1⟩} : Finset (Fin g)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have h2 : (if h2 : (e.val - g * g) / g + 1 < g then ({⟨(e.val - g * g) / g + 1, h2⟩} : Finset (Fin g)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have hu := Finset.card_union_le
          (if h1 : (e.val - g * g) / g < g then {⟨(e.val - g * g) / g, h1⟩} else ∅)
          (if h2 : (e.val - g * g) / g + 1 < g then {⟨(e.val - g * g) / g + 1, h2⟩} else ∅)
        omega
    have hCcard : ∀ e, (edgeCols e).card ≤ 2 := by
      intro e; simp only [edgeCols]
      split_ifs <;> try simp
      all_goals
        have h1 : (if h1 : e.val % g < g then ({⟨e.val % g, h1⟩} : Finset (Fin g)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have h2 : (if h2 : e.val % g + 1 < g then ({⟨e.val % g + 1, h2⟩} : Finset (Fin g)) else ∅).card ≤ 1 := by
          split_ifs <;> simp
        have hu := Finset.card_union_le
          (if h1 : e.val % g < g then {⟨e.val % g, h1⟩} else ∅)
          (if h2 : e.val % g + 1 < g then {⟨e.val % g + 1, h2⟩} else ∅)
        omega
    let R : Finset (Fin g) := L.foldr (fun e acc => edgeRows e ∪ acc) ∅
    let C : Finset (Fin g) := L.foldr (fun e acc => edgeCols e ∪ acc) ∅
    have hRle : ∀ (L' : List (Fin (2 * (g * g)))),
        (L'.foldr (fun e acc => edgeRows e ∪ acc) ∅).card ≤ 2 * L'.length := by
      intro L'; induction L' with
      | nil => simp
      | cons e es ih =>
        simp only [List.foldr_cons, List.length_cons]
        have := Finset.card_union_le (edgeRows e) (es.foldr (fun e acc => edgeRows e ∪ acc) ∅)
        have := hRcard e; omega
    have hCle : ∀ (L' : List (Fin (2 * (g * g)))),
        (L'.foldr (fun e acc => edgeCols e ∪ acc) ∅).card ≤ 2 * L'.length := by
      intro L'; induction L' with
      | nil => simp
      | cons e es ih =>
        simp only [List.foldr_cons, List.length_cons]
        have := Finset.card_union_le (edgeCols e) (es.foldr (fun e acc => edgeCols e ∪ acc) ∅)
        have := hCcard e; omega
    have hRne : (Finset.univ \ R).Nonempty := Finset.sdiff_nonempty.mpr (fun hsub => by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_fin] at h1
      have h2 : R.card ≤ 2 * L.length := hRle L; omega)
    have hCne : (Finset.univ \ C).Nonempty := Finset.sdiff_nonempty.mpr (fun hsub => by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_fin] at h1
      have h2 : C.card ≤ 2 * L.length := hCle L; omega)
    rcases hRne with ⟨r0, hr0⟩
    rcases hCne with ⟨c0, hc0⟩
    have hr0_not : r0 ∉ R := (Finset.mem_sdiff.mp hr0).2
    have hc0_not : c0 ∉ C := (Finset.mem_sdiff.mp hc0).2
    let i0 : Fin (g * g) := ⟨r0.val * g + c0.val, by
      calc r0.val * g + c0.val < r0.val * g + g := Nat.add_lt_add_left c0.isLt _
        _ = (r0.val + 1) * g := by rw [Nat.succ_mul]
        _ ≤ g * g := Nat.mul_le_mul_right g r0.isLt⟩
    refine ⟨i0, fun ⟨v, hv, e, heL, hev⟩ => ?_⟩
    simp only [B, cross, decide_eq_true_eq] at hv
    have hi0_r : i0.val / g = r0.val := by
      change (r0.val * g + c0.val) / g = r0.val
      rw [Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt c0.isLt, Nat.add_zero]
    have hi0_c : i0.val % g = c0.val := by
      change (r0.val * g + c0.val) % g = c0.val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c0.isLt]
    rw [hi0_r, hi0_c] at hv
    -- Show that v.val / g ∈ edgeRows e and v.val % g ∈ edgeCols e.
    have hmem_fold : ∀ {f : Fin (2 * (g * g)) → Finset (Fin g)} (L' : List (Fin (2 * (g * g))))
        (x : Fin g), e ∈ L' → x ∈ f e → x ∈ L'.foldr (fun e acc => f e ∪ acc) ∅ := by
      intro f L' x heL' hx
      induction L' with
      | nil => cases heL'
      | cons e' es ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp heL' with rfl | hmem
        · exact Finset.mem_union_left _ hx
        · exact Finset.mem_union_right _ (ih hmem)
    rcases hv with hvr | hvc
    · apply hr0_not
      apply hmem_fold L _ heL
      simp only [edgeRows]
      simp only [gridHypergraph] at hev
      by_cases he : e.val < g * g
      · rw [if_pos he] at hev ⊢
        have hr_lt : e.val / g < g := Nat.div_lt_of_lt_mul he
        rw [dif_pos hr_lt]
        have hveq : v.val / g = e.val / g := by
          split_ifs at hev with hc
          · simp only [decide_eq_true_eq] at hev
            rcases hev with h1 | h2
            · rw [h1, Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt (Nat.mod_lt _ hg), Nat.add_zero]
            · rw [h2, Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt hc, Nat.add_zero]
          · simp only [decide_eq_true_eq] at hev
            rw [hev, Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt (Nat.mod_lt _ hg), Nat.add_zero]
        exact Finset.mem_singleton.mpr (Fin.ext (hvr.symm.trans hveq))
      · rw [if_neg he] at hev ⊢
        have he' : e.val - g * g < g * g := by have := e.isLt; omega
        have hr_lt : (e.val - g * g) / g < g := Nat.div_lt_of_lt_mul he'
        split_ifs at hev with hr1
        · simp only [decide_eq_true_eq] at hev
          rcases hev with h1 | h2
          · apply Finset.mem_union_left
            rw [dif_pos hr_lt]
            have hveq : v.val / g = (e.val - g * g) / g := by
              rw [h1, Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt (Nat.mod_lt _ hg), Nat.add_zero]
            exact Finset.mem_singleton.mpr (Fin.ext (hvr.symm.trans hveq))
          · apply Finset.mem_union_right
            rw [dif_pos hr1]
            have hveq : v.val / g = (e.val - g * g) / g + 1 := by
              rw [h2, Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt (Nat.mod_lt _ hg), Nat.add_zero]
            exact Finset.mem_singleton.mpr (Fin.ext (hvr.symm.trans hveq))
        · simp only [decide_eq_true_eq] at hev
          apply Finset.mem_union_left
          rw [dif_pos hr_lt]
          have hveq : v.val / g = (e.val - g * g) / g := by
            rw [hev, Nat.mul_comm _ _, Nat.mul_add_div hg, Nat.div_eq_of_lt (Nat.mod_lt _ hg), Nat.add_zero]
          exact Finset.mem_singleton.mpr (Fin.ext (hvr.symm.trans hveq))
    · apply hc0_not
      apply hmem_fold L _ heL
      simp only [edgeCols]
      simp only [gridHypergraph] at hev
      by_cases he : e.val < g * g
      · rw [if_pos he] at hev ⊢
        have hc_lt : e.val % g < g := Nat.mod_lt _ hg
        split_ifs at hev with hc1
        · simp only [decide_eq_true_eq] at hev
          rcases hev with h1 | h2
          · apply Finset.mem_union_left
            rw [dif_pos hc_lt]
            have hveq : v.val % g = e.val % g := by
              rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
            exact Finset.mem_singleton.mpr (Fin.ext (hvc.symm.trans hveq))
          · apply Finset.mem_union_right
            rw [dif_pos hc1]
            have hveq : v.val % g = e.val % g + 1 := by
              rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc1]
            exact Finset.mem_singleton.mpr (Fin.ext (hvc.symm.trans hveq))
        · simp only [decide_eq_true_eq] at hev
          apply Finset.mem_union_left
          rw [dif_pos hc_lt]
          have hveq : v.val % g = e.val % g := by
            rw [hev, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
          exact Finset.mem_singleton.mpr (Fin.ext (hvc.symm.trans hveq))
      · rw [if_neg he] at hev ⊢
        have hc_lt : (e.val - g * g) % g < g := Nat.mod_lt _ hg
        rw [dif_pos hc_lt]
        have hveq : v.val % g = (e.val - g * g) % g := by
          split_ifs at hev with hr1
          · simp only [decide_eq_true_eq] at hev
            rcases hev with h1 | h2
            · rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
            · rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
          · simp only [decide_eq_true_eq] at hev
            rw [hev, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
        exact Finset.mem_singleton.mpr (Fin.ext (hvc.symm.trans hveq))
  exact ⟨⟨B, hord⟩, fun D => part1 B D hord⟩

end OMA.S_mo_368306.Proof

theorem OMA.solution : type_of% @OMA.S_mo_368306.main :=
  ⟨OMA.S_mo_368306.Proof.part1,
   OMA.S_mo_368306.Proof.part2,
   OMA.S_mo_368306.Proof.part3,
   OMA.S_mo_368306.Proof.part4⟩
