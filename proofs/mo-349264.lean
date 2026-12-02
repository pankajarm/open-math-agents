import OMAStatements.S_mo_349264
import Mathlib

namespace Mo349264
open OMA.S_mo_349264 SimpleGraph

variable {n : ℕ}

theorem cost_nil (w : EdgeWeights n) (u : Fin n) :
    walkCost w (Walk.nil : (completeGraph (Fin n)).Walk u u) = 0 := by
  simp [walkCost]

theorem cost_cons (w : EdgeWeights n) {u x v : Fin n} (h : (completeGraph (Fin n)).Adj u x)
    (p : (completeGraph (Fin n)).Walk x v) :
    walkCost w (Walk.cons h p) = w s(u, x) + walkCost w p := by
  simp [walkCost]

theorem cost_append (w : EdgeWeights n) {u x v : Fin n} (p : (completeGraph (Fin n)).Walk u x)
    (q : (completeGraph (Fin n)).Walk x v) :
    walkCost w (p.append q) = walkCost w p + walkCost w q := by
  simp [walkCost, Walk.edges_append]

theorem cost_reverse (w : EdgeWeights n) {u v : Fin n} (p : (completeGraph (Fin n)).Walk u v) :
    walkCost w p.reverse = walkCost w p := by
  simp [walkCost, Walk.edges_reverse, List.sum_reverse]

theorem cost_nonneg {w : EdgeWeights n} (hw : PositiveWeights w) {u v : Fin n}
    (p : (completeGraph (Fin n)).Walk u v) : 0 ≤ walkCost w p := by
  induction p with
  | nil => simp [cost_nil]
  | cons h p ih =>
    rw [cost_cons]
    have := hw _ _ h.ne
    linarith

theorem nil_of_cost {w : EdgeWeights n} (hw : PositiveWeights w) {u v : Fin n}
    (p : (completeGraph (Fin n)).Walk u v) (hp : walkCost w p ≤ 0) : p.Nil := by
  cases p with
  | nil => exact Walk.Nil.nil
  | cons h p =>
    rw [cost_cons] at hp
    have := hw _ _ h.ne
    have := cost_nonneg hw p
    linarith

theorem sub_shortest {w : EdgeWeights n} {u v : Fin n}
    {P : (completeGraph (Fin n)).Walk u v} (hP : IsShortest w P) (x : Fin n)
    (hx : x ∈ P.support) :
    IsShortest w (P.takeUntil x hx) ∧ IsShortest w (P.dropUntil x hx) := by
  have hs := congrArg (walkCost w) (P.take_spec hx)
  rw [cost_append] at hs
  constructor
  · intro q
    have := hP (q.append (P.dropUntil x hx))
    rw [cost_append] at this
    linarith
  · intro q
    have := hP ((P.takeUntil x hx).append q)
    rw [cost_append] at this
    linarith

/-- a walk between two support points of a shortest walk with cost at most the
difference of positions. -/
theorem exists_short {w : EdgeWeights n} {u v : Fin n}
    {P : (completeGraph (Fin n)).Walk u v} (hP : IsShortest w P) (x y : Fin n)
    (hx : x ∈ P.support) (hy : y ∈ P.support) :
    ∃ r : (completeGraph (Fin n)).Walk x y,
      walkCost w r ≤ |walkCost w (P.takeUntil y hy) - walkCost w (P.takeUntil x hx)| := by
  have hsx := congrArg (walkCost w) (P.take_spec hx)
  have hsy := congrArg (walkCost w) (P.take_spec hy)
  rw [cost_append] at hsx hsy
  have hy' := hy
  rw [← P.take_spec hx, Walk.mem_support_append_iff] at hy'
  rcases hy' with h1 | h1
  · -- y lies on the initial part up to x
    set T := P.takeUntil x hx
    have hs := congrArg (walkCost w) (T.take_spec h1)
    rw [cost_append] at hs
    have hTy := (sub_shortest hP y hy).1 (T.takeUntil y h1)
    refine ⟨(T.dropUntil y h1).reverse, ?_⟩
    rw [cost_reverse]
    refine le_trans ?_ (neg_le_abs _)
    linarith
  · set D := P.dropUntil x hx
    have hs := congrArg (walkCost w) (D.take_spec h1)
    rw [cost_append] at hs
    have hDy := (sub_shortest hP y hy).2 (D.dropUntil y h1)
    refine ⟨D.takeUntil y h1, ?_⟩
    refine le_trans ?_ (le_abs_self _)
    linarith

theorem pos_bounds {w : EdgeWeights n} (hw : PositiveWeights w) {u v : Fin n}
    (P : (completeGraph (Fin n)).Walk u v) (x : Fin n) (hx : x ∈ P.support) :
    0 ≤ walkCost w (P.takeUntil x hx) ∧ walkCost w (P.takeUntil x hx) ≤ walkCost w P := by
  have hs := congrArg (walkCost w) (P.take_spec hx)
  rw [cost_append] at hs
  have := cost_nonneg hw (P.dropUntil x hx)
  exact ⟨cost_nonneg hw _, by linarith⟩

theorem c_zero {w : EdgeWeights n} (hw : PositiveWeights w) {u v : Fin n}
    (P : (completeGraph (Fin n)).Walk u v) (x : Fin n) (hx : x ∈ P.support)
    (h : walkCost w (P.takeUntil x hx) ≤ 0) : x = u :=
  (nil_of_cost hw _ h).eq.symm

theorem c_full {w : EdgeWeights n} (hw : PositiveWeights w) {u v : Fin n}
    (P : (completeGraph (Fin n)).Walk u v) (x : Fin n) (hx : x ∈ P.support)
    (h : walkCost w P ≤ walkCost w (P.takeUntil x hx)) : x = v := by
  have hs := congrArg (walkCost w) (P.take_spec hx)
  rw [cost_append] at hs
  exact (nil_of_cost hw (P.dropUntil x hx) (by linarith)).eq

theorem endpoints {w : EdgeWeights n} (hw : PositiveWeights w) {u v u' v' : Fin n}
    {P : (completeGraph (Fin n)).Walk u v} {Q : (completeGraph (Fin n)).Walk u' v'}
    (hP : IsShortest w P) (hQ : IsShortest w Q)
    (hS : ∀ z, z ∈ P.support ↔ z ∈ Q.support) :
    (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u) := by
  have hu' : u' ∈ P.support := (hS u').2 Q.start_mem_support
  have hv' : v' ∈ P.support := (hS v').2 Q.end_mem_support
  have hu : u ∈ Q.support := (hS u).1 P.start_mem_support
  have hv : v ∈ Q.support := (hS v).1 P.end_mem_support
  obtain ⟨r, hr⟩ := exists_short hP u' v' hu' hv'
  obtain ⟨r', hr'⟩ := exists_short hQ u v hu hv
  have h1 := hQ r
  have h2 := hP r'
  obtain ⟨a0, a1⟩ := pos_bounds hw P u' hu'
  obtain ⟨b0, b1⟩ := pos_bounds hw P v' hv'
  obtain ⟨c0, c1⟩ := pos_bounds hw Q u hu
  obtain ⟨d0, d1⟩ := pos_bounds hw Q v hv
  have e1 : |walkCost w (P.takeUntil v' hv') - walkCost w (P.takeUntil u' hu')| ≤ walkCost w P :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have e2 : |walkCost w (Q.takeUntil v hv) - walkCost w (Q.takeUntil u hu)| ≤ walkCost w Q :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rcases abs_cases (walkCost w (P.takeUntil v' hv') - walkCost w (P.takeUntil u' hu')) with
    ⟨h, -⟩ | ⟨h, -⟩
  · left
    exact ⟨c_zero hw P u' hu' (by linarith), c_full hw P v' hv' (by linarith)⟩
  · right
    exact ⟨c_full hw P u' hu' (by linarith), c_zero hw P v' hv' (by linarith)⟩

theorem tail_shortest {w : EdgeWeights n} {u x v : Fin n} (h : (completeGraph (Fin n)).Adj u x)
    {P : (completeGraph (Fin n)).Walk x v} (hP : IsShortest w (Walk.cons h P)) :
    IsShortest w P := by
  intro r
  have := hP (Walk.cons h r)
  rw [cost_cons, cost_cons] at this
  linarith

theorem first_le {w : EdgeWeights n} (hw : PositiveWeights w) {u x y v : Fin n}
    (h : (completeGraph (Fin n)).Adj u x) (h' : (completeGraph (Fin n)).Adj u y)
    {P : (completeGraph (Fin n)).Walk x v} (hP : IsShortest w (Walk.cons h P))
    (hy : y ∈ P.support) (hxy : x ≠ y) : w s(u, x) < w s(u, y) := by
  have hs := congrArg (walkCost w) (P.take_spec hy)
  rw [cost_append] at hs
  have hpos : 0 < walkCost w (P.takeUntil y hy) := by
    by_contra hc
    exact hxy (nil_of_cost hw _ (not_lt.mp hc)).eq
  have := hP (Walk.cons h' (P.dropUntil y hy))
  rw [cost_cons, cost_cons] at this
  linarith

theorem same_walk {w : EdgeWeights n} (hw : PositiveWeights w) : ∀ {u v : Fin n}
    (P Q : (completeGraph (Fin n)).Walk u v), P.IsPath → Q.IsPath → IsShortest w P →
    IsShortest w Q → (∀ z, z ∈ P.support ↔ z ∈ Q.support) → P = Q := by
  intro u v P
  induction P with
  | nil =>
    intro Q _ _ _ hQs _
    have := hQs Walk.nil
    rw [cost_nil] at this
    exact (Walk.eq_nil_iff_nil.mpr (nil_of_cost hw Q this)).symm
  | @cons u x v h P' ih =>
    intro Q hPp hQp hPs hQs hS
    cases Q with
    | nil =>
      have := hPs Walk.nil
      rw [cost_nil, cost_cons] at this
      have := hw _ _ h.ne
      have := cost_nonneg hw P'
      linarith
    | @cons _ y _ h' Q' =>
      rw [Walk.cons_isPath_iff] at hPp hQp
      have hxy : x = y := by
        by_contra hxy
        have hyP : y ∈ P'.support := by
          have := (hS y).2 (by simp [Walk.support_cons])
          simp only [Walk.support_cons, List.mem_cons] at this
          rcases this with h1 | h1
          · exact absurd h1 h'.ne.symm
          · exact h1
        have hxQ : x ∈ Q'.support := by
          have := (hS x).1 (by simp [Walk.support_cons])
          simp only [Walk.support_cons, List.mem_cons] at this
          rcases this with h1 | h1
          · exact absurd h1 h.ne.symm
          · exact h1
        have a1 := first_le hw h h' hPs hyP hxy
        have a2 := first_le hw h' h hQs hxQ (Ne.symm hxy)
        linarith
      subst hxy
      have : P' = Q' := by
        refine ih Q' hPp.1 hQp.1 (tail_shortest h hPs) (tail_shortest h' hQs) ?_
        intro z
        constructor
        · intro hz
          have := (hS z).1 (by simp [Walk.support_cons, hz])
          simp only [Walk.support_cons, List.mem_cons] at this
          rcases this with h1 | h1
          · subst h1; exact absurd hz hPp.2
          · exact h1
        · intro hz
          have := (hS z).2 (by simp [Walk.support_cons, hz])
          simp only [Walk.support_cons, List.mem_cons] at this
          rcases this with h1 | h1
          · subst h1; exact absurd hz hQp.2
          · exact h1
      subst this
      rfl

def build : (a : Fin n) → List (Fin n) → Σ v : Fin n, (completeGraph (Fin n)).Walk a v
  | a, [] => ⟨a, Walk.nil⟩
  | a, b :: l => if h : a ≠ b then ⟨(build b l).1, Walk.cons h (build b l).2⟩ else build a l

theorem build_spec : ∀ (a : Fin n) (l : List (Fin n)), (a :: l).Pairwise (· < ·) →
    (build a l).2.support = a :: l ∧ a ≤ (build a l).1 ∧ (l ≠ [] → a < (build a l).1) ∧
    walkCost (lineWeights n) (build a l).2 = ((build a l).1.val : ℝ) - a.val
  | a, [], _ => by simp [build, cost_nil]
  | a, b :: l, hp => by
    have hab : a < b := List.rel_of_pairwise_cons hp (by simp)
    have hp' : (b :: l).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
    obtain ⟨i1, i2, -, i4⟩ := build_spec b l hp'
    have hne : a ≠ b := ne_of_lt hab
    rw [build, dif_pos hne]
    refine ⟨by simp [Walk.support_cons, i1], le_of_lt (lt_of_lt_of_le hab i2),
      fun _ => lt_of_lt_of_le hab i2, ?_⟩
    simp only
    rw [cost_cons, i4]
    simp only [lineWeights, Sym2.lift_mk]
    have : (a.val : ℝ) < b.val := by exact_mod_cast hab
    rw [abs_of_neg (by linarith)]
    ring

theorem line_lower {a b : Fin n} (q : (completeGraph (Fin n)).Walk a b) :
    |(b.val : ℝ) - a.val| ≤ walkCost (lineWeights n) q := by
  induction q with
  | nil => simp [cost_nil]
  | @cons a x b h q ih =>
    rw [cost_cons]
    have e : lineWeights n s(a, x) = |(a.val : ℝ) - x.val| := by simp [lineWeights]
    rw [e]
    have := abs_sub_le (b.val : ℝ) x.val a.val
    have h2 := abs_sub_comm (a.val : ℝ) x.val
    linarith

theorem line_pos : PositiveWeights (lineWeights n) := by
  intro u v h
  simp only [lineWeights, Sym2.lift_mk]
  apply abs_pos.mpr
  intro h0
  apply h
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp h0

noncomputable def ofFinset (S : Finset (Fin n)) (hS : 1 < S.card) :
    ShortestPaths n (lineWeights n) := by
  have hL : S.sort (· ≤ ·) ≠ [] := by
    intro h
    have := Finset.length_sort (s := S) (r := (· ≤ ·))
    rw [h] at this
    simp at this
    omega
  have hpw : ((S.sort (· ≤ ·)).head hL :: (S.sort (· ≤ ·)).tail).Pairwise (· < ·) := by
    rw [List.cons_head_tail]
    exact (Finset.sortedLT_sort S).pairwise
  have htl : (S.sort (· ≤ ·)).tail ≠ [] := by
    intro h
    have := Finset.length_sort (s := S) (r := (· ≤ ·))
    rw [← List.cons_head_tail hL, h] at this
    simp at this
    omega
  have i1 := (build_spec _ _ hpw).1
  have i3 := (build_spec _ _ hpw).2.2.1
  have i4 := (build_spec _ _ hpw).2.2.2
  refine ⟨⟨_, _, (build ((S.sort (· ≤ ·)).head hL) (S.sort (· ≤ ·)).tail).2⟩, i3 htl, ?_, ?_⟩
  · apply Walk.IsPath.mk'
    rw [i1, List.cons_head_tail]
    exact Finset.sort_nodup _ _
  · intro q
    rw [i4]
    exact le_trans (le_abs_self _) (line_lower q)

theorem ofFinset_support (S : Finset (Fin n)) (hS : 1 < S.card) :
    (ofFinset S hS).1.2.2.support = S.sort (· ≤ ·) := by
  have hL : S.sort (· ≤ ·) ≠ [] := by
    intro h
    have := Finset.length_sort (s := S) (r := (· ≤ ·))
    rw [h] at this
    simp at this
    omega
  have hpw : ((S.sort (· ≤ ·)).head hL :: (S.sort (· ≤ ·)).tail).Pairwise (· < ·) := by
    rw [List.cons_head_tail]
    exact (Finset.sortedLT_sort S).pairwise
  change (build ((S.sort (· ≤ ·)).head hL) (S.sort (· ≤ ·)).tail).2.support = _
  rw [(build_spec _ _ hpw).1, List.cons_head_tail]

end Mo349264

open OMA.S_mo_349264 in
theorem OMA.solution : type_of% @OMA.S_mo_349264.main := by
  intro n
  refine ⟨Mo349264.line_pos, fun w hw => ?_⟩
  have hcard : ∀ p : ShortestPaths n w, 1 < p.1.2.2.support.toFinset.card := fun p =>
    Finset.one_lt_card.mpr ⟨p.1.1, by simp, p.1.2.1, by simp, ne_of_lt p.2.1⟩
  refine Cardinal.mk_le_of_injective (f := fun p => Mo349264.ofFinset _ (hcard p)) ?_
  rintro ⟨⟨u, v, P⟩, huv, hPp, hPs⟩ ⟨⟨u', v', Q⟩, huv', hQp, hQs⟩ heq
  have h1 := congrArg (fun z : ShortestPaths n (lineWeights n) => z.1.2.2.support) heq
  simp only at h1
  rw [Mo349264.ofFinset_support, Mo349264.ofFinset_support] at h1
  have h2 : P.support.toFinset = Q.support.toFinset := by
    have := congrArg List.toFinset h1
    simpa [Finset.sort_toFinset] using this
  have hS : ∀ z, z ∈ P.support ↔ z ∈ Q.support := fun z => by
    rw [← List.mem_toFinset, h2, List.mem_toFinset]
  rcases Mo349264.endpoints hw hPs hQs hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := Mo349264.same_walk hw P Q hPp hQp hPs hQs hS
    apply Subtype.ext
    dsimp only at this ⊢
    rw [this]
  · exact absurd (lt_trans huv huv') (lt_irrefl _)

