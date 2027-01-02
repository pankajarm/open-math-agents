import OMAStatements.S_mo_143298_c2
import Mathlib

namespace Mo143298c2

open OMA.S_mo_143298_c2

variable {N : ℕ} {S : Fin N → Type}

/-- Any two basis directions used by one configuration of nonzero coefficient get the same
canonical label. -/
lemma link_label {v : (∀ n, S n) → ℂ} {x : ∀ n, S n} (hx : v x ≠ 0) (n m : Fin N) :
    label v n (x n) = label v m (x m) :=
  Quot.sound ⟨x, hx, rfl, rfl⟩

/-- A nonzero value of a branch vector comes from a configuration of nonzero coefficient that is
labelled by that branch at every subsystem. -/
lemma branch_ne_zero {K : Type} {v : (∀ n, S n) → ℂ} {c : ∀ n, S n → K} {k : K}
    {x : ∀ n, S n} (h : branch v c k x ≠ 0) : (∀ n, c n (x n) = k) ∧ v x ≠ 0 := by
  by_cases hm : x ∈ {y : ∀ n, S n | ∀ n, c n (y n) = k}
  · refine ⟨hm, ?_⟩
    intro h0
    exact h (by rw [branch, Set.indicator_of_mem hm, h0])
  · exact absurd (by rw [branch, Set.indicator_of_notMem hm]) h

/-- A branch carrying a nonzero vector has positive weight. -/
lemma weight_pos [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] {K : Type}
    {v : (∀ n, S n) → ℂ} {c : ∀ n, S n → K} {k : K} {x : ∀ n, S n}
    (h : branch v c k x ≠ 0) : 0 < weight v c k := by
  have h1 : 0 < ‖branch v c k x‖ ^ 2 := by
    have := norm_pos_iff.mpr h
    positivity
  refine lt_of_lt_of_le h1 ?_
  exact Finset.single_le_sum (f := fun y : ∀ n, S n => ‖branch v c k y‖ ^ 2)
    (fun y _ => by positivity) (Finset.mem_univ x)

/-- A branch of positive weight carries a nonzero vector. -/
lemma exists_of_weight_pos [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] {K : Type}
    {v : (∀ n, S n) → ℂ} {c : ∀ n, S n → K} {k : K} (h : 0 < weight v c k) :
    ∃ x : ∀ n, S n, branch v c k x ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  rw [weight] at h
  simp only [hcon, norm_zero] at h
  simp at h

end Mo143298c2

open Mo143298c2 OMA.S_mo_143298_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_143298_c2.main := by
  intro N hN S _ _ v
  refine ⟨fun x hx n m => link_label hx n m, ?_, ?_⟩
  · -- the canonical labelling is the finest one, and has the most branches of positive weight
    intro K c hc
    have key : ∀ p q : Slot N S, Link v p q → c p.1 p.2 = c q.1 q.2 := by
      intro p q h
      obtain ⟨x, hx, hp, hq⟩ := h
      calc c p.1 p.2 = c p.1 (x p.1) := by rw [hp]
        _ = c q.1 (x q.1) := hc x hx _ _
        _ = c q.1 q.2 := by rw [hq]
    refine ⟨Quot.lift (fun p : Slot N S => c p.1 p.2) key, fun n s => rfl, ?_⟩
    intro k hk
    obtain ⟨x, hxb⟩ := exists_of_weight_pos hk
    obtain ⟨hm, hx⟩ := branch_ne_zero hxb
    set n₀ : Fin N := ⟨0, hN⟩ with hn₀
    refine ⟨label v n₀ (x n₀), ?_, hm n₀⟩
    have hmem : x ∈ {y : ∀ n, S n | ∀ n, label v n (y n) = label v n₀ (x n₀)} :=
      fun n => link_label hx n n₀
    refine weight_pos (x := x) ?_
    rw [branch, Set.indicator_of_mem hmem]
    exact hx
  · -- the branch vectors of any such labelling sum to v and are pairwise orthogonal
    intro K _ c hc
    set n₀ : Fin N := ⟨0, hN⟩ with hn₀
    constructor
    · intro x
      by_cases hx : v x = 0
      · have hzero : ∀ k : K, branch v c k x = 0 := by
          intro k
          by_cases hm : x ∈ {y : ∀ n, S n | ∀ n, c n (y n) = k}
          · rw [branch, Set.indicator_of_mem hm, hx]
          · rw [branch, Set.indicator_of_notMem hm]
        simp only [hzero, Finset.sum_const_zero, hx]
      · have hmem : x ∈ {y : ∀ n, S n | ∀ n, c n (y n) = c n₀ (x n₀)} :=
          fun n => hc x hx n n₀
        have hsum : ∑ k : K, branch v c k x = branch v c (c n₀ (x n₀)) x := by
          refine Finset.sum_eq_single _ ?_ ?_
          · intro k _ hk
            refine Set.indicator_of_notMem (fun hmk => hk ?_) v
            exact ((hmk : ∀ n, c n (x n) = k) n₀).symm
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [hsum, branch, Set.indicator_of_mem hmem]
    · intro k l hkl
      have hterm : ∀ x : ∀ n, S n,
          (starRingEnd ℂ) (branch v c k x) * branch v c l x = 0 := by
        intro x
        by_cases hk : x ∈ {y : ∀ n, S n | ∀ n, c n (y n) = k}
        · have hl : x ∉ {y : ∀ n, S n | ∀ n, c n (y n) = l} := by
            intro hl
            exact hkl (((hk : ∀ n, c n (x n) = k) n₀).symm.trans
              ((hl : ∀ n, c n (x n) = l) n₀))
          simp only [branch]
          rw [Set.indicator_of_notMem hl, mul_zero]
        · simp only [branch]
          rw [Set.indicator_of_notMem hk, map_zero, zero_mul]
      simp only [hterm, Finset.sum_const_zero]
