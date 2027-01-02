import OMAStatements.S_mo_199843_c2
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open OMA.S_mo_199843_c2

open scoped Classical
variable (G : Graph)

private lemma pzero (x : Y) : paths G 0 x = if x = ⊥ then 1 else 0 := rfl
private lemma pstep (n : ℕ) (x : Y) :
    paths G (n+1) x = U G (paths G n) x + D G (paths G n) x := rfl

private lemma supported (n : ℕ) (x : Y) (h : n < rank x) : paths G n x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [pzero, if_neg]
    intro e
    simp [e, rank] at h
  | succ n ih =>
    rw [pstep, U, D]
    apply Nat.add_eq_zero_iff.mpr
    constructor
    · apply Finset.sum_eq_zero
      intro y hy
      have := ((G.lower x y).mp hy).2
      exact ih y (by omega)
    · apply Finset.sum_eq_zero
      intro y hy
      have := ((G.upper x y).mp hy).2
      exact ih y (by omega)

private lemma nextDown (h : ∀ f x, D G (U G f) x = U G (D G f) x + f x)
    (n : ℕ) (x : Y) : D G (paths G (n+1)) x = (n+1) * paths G n x := by
  have push (k : ℕ) (x : Y) :
      D G (paths G (k+1)) x =
      U G (D G (paths G k)) x + paths G k x + D G (D G (paths G k)) x := by
    rw [← h]
    simp only [D, pstep, Finset.sum_add_distrib]
  induction n generalizing x with
  | zero =>
    have hx (z : Y) : D G (paths G 0) z = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      have := ((G.upper z y).mp hy).2
      exact supported G _ y (by omega)
    rw [push]
    rw [show D G (paths G 0) = (fun _ => 0) from funext hx]
    simp [U, D]
  | succ n ih =>
    rw [push]
    have iu : U G (D G (paths G (n+1))) x = (n+1)*U G (paths G n) x := by
      simp only [U, ih, Finset.mul_sum]
    have idn : D G (D G (paths G (n+1))) x = (n+1)*D G (paths G n) x := by
      change (∑ y ∈ G.hi x, D G (paths G (n+1)) y) = _
      simp_rw [ih]
      rw [← Finset.mul_sum]
      rfl
    rw [iu, idn, pstep]
    ring

private lemma shiftSum (m k : ℕ) (hm : m ≤ k) (S : Finset Y) :
    ∑ y ∈ S, paths G m y =
      ∑ y ∈ G.ball k, if y ∈ S then paths G m y else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun y hy => (Finset.mem_filter.mp hy).2) ?_
  intro y hy h
  have ho : y ∉ G.ball k := fun ha => h (Finset.mem_filter.mpr ⟨ha,hy⟩)
  exact supported G m y (lt_of_le_of_lt hm (lt_of_not_ge fun hk =>
    ho ((G.exactBall k y).mpr hk)))
private lemma slide (m n k : ℕ) (hm : m ≤ k) (hn : n ≤ k) :
    (∑ x ∈ G.ball k, paths G (m+1) x * paths G n x) =
    ∑ x ∈ G.ball k, paths G m x * paths G (n+1) x := by
  have e (r : ℕ) (hr : r ≤ k) (x : Y) :
      paths G (r+1) x = ∑ y ∈ G.ball k,
        ((if y ∈ G.lo x then paths G r y else 0) +
         (if y ∈ G.hi x then paths G r y else 0)) := by
    rw [pstep, U, D, shiftSum G r k hr, shiftSum G r k hr (G.hi x),
      Finset.sum_add_distrib]
  conv_lhs =>
    arg 2
    ext x
    rw [e m hm, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [e n hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [G.upper, G.lower, add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [add_comm]

private lemma splitPaths (k m n : ℕ) (h : m+n ≤ k) :
    (∑ x ∈ G.ball k, paths G m x * paths G n x) = paths G (m+n) ⊥ := by
  induction m generalizing n with
  | zero =>
    have hbot : (⊥ : Y) ∈ G.ball k := (G.exactBall _ _).mpr (by simp [rank])
    simp [pzero, hbot]
  | succ m ih =>
    rw [slide G m n k (by omega) (by omega), ih (n+1) (by omega),
      show m + (n+1) = m.succ + n by omega]

theorem OMA.solution : type_of% @OMA.S_mo_199843_c2.main := by
  intro G h
  refine ⟨nextDown G h, ?_⟩
  have ret (n : ℕ) : paths G (n+n) ⊥ = ∏ i ∈ Finset.range n, (2*i+1) := by
    induction n with
    | zero => simp [pzero]
    | succ n ih =>
      rw [show n.succ+n.succ = n+n+1+1 by omega, pstep, nextDown G h,
        ih, Finset.prod_range_succ]
      have hz : U G (paths G (n+n+1)) ⊥ = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have := ((G.lower ⊥ y).mp hy).2
        simp [rank] at this
      rw [hz]
      ring
  intro n
  rw [← ret, ← splitPaths G (n+n) n n le_rfl]
  simp only [pow_two]
  apply Finset.sum_subset
  · intro x hx
    exact (G.exactBall _ x).mpr (((G.exactBall _ x).mp hx).trans (Nat.le_add_right _ _))
  · intro x _ hx
    have hn : n < rank x := lt_of_not_ge (fun hk => hx ((G.exactBall n x).mpr hk))
    rw [supported G n x hn, zero_mul]
