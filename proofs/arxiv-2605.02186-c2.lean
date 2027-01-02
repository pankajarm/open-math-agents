import OMAStatements.S_arxiv_2605_02186_c2

open OMA.S_arxiv_2605_02186_c2

private lemma invariant {H K S : Type} [AddCommGroup H] [AddCommGroup K] [AddCommGroup S]
    {T D : H →+ H} (e : Extension T D K S) (x : H) (hx : D (T x) = T (D x)) :
    D (T (T x)) = T (D (T x)) := by
  have lift (y : H) (hy : D (T y) = T (D y)) : e.M (e.J y) = e.J (D y) := by
    let r := e.M (e.J y) - e.J (D y)
    have hr : e.R r = 0 := by
      unfold r
      rw [map_sub, e.compress, e.project, sub_self]
    have hn : e.R (e.N r) = 0 := by
      unfold r
      rw [map_sub, e.normal, e.extend, e.extend, map_sub, e.compress, e.project, hy, sub_self]
    apply sub_eq_zero.mp
    apply e.definite
    change e.form (e.M (e.J y) - e.J (D y)) r = 0
    rw [e.sub, e.adjoint, e.perp y _ hn, e.perp _ _ hr, sub_self]
  have ht : e.M (e.J (T x)) = e.J (D (T x)) := by
    rw [← e.extend, ← e.normal, lift x hx, e.extend, hx]
  rw [← e.compress, ← e.extend, ← e.normal, ht, e.extend, e.project]

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_02186_c2.main := by
  intro V W K S _ _ _ _ T D e tail gen
  by_cases hn : ∃ w, (T (0,w)).1 ≠ 0
  · left
    let F := fun x : V => D (T (x,0)) = T (D (x,0))
    have split (x : V) (w : W) : (x,w) = (x,0) + (0,w) := by simp
    have project (p : V × W) (hp : D (T p) = T (D p)) : F p.1 := by
      rcases p with ⟨x,w⟩
      rw [split x w, map_add, map_add, map_add, map_add, tail] at hp
      exact add_right_cancel hp
    have hF : ∀ x, F x := by
      apply gen hn F
      · intro w
        exact project _ (invariant e _ (tail w))
      · intro x y hx hy
        unfold F at hx hy ⊢
        have plus : (x+y,(0:W)) = (x,0)+(y,0) := by simp
        rw [plus, map_add, map_add, map_add, map_add, hx, hy]
      · intro x hx
        exact project _ (invariant e _ hx)
    rintro ⟨x,w⟩
    have hx := hF x
    unfold F at hx
    rw [split x w, map_add, map_add, map_add, map_add, hx, tail]
  · right
    intro w
    exact Classical.byContradiction fun h => hn ⟨w,h⟩
