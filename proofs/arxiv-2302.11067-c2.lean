import OMAStatements.S_arxiv_2302_11067_c2

open List OMA.S_arxiv_2302_11067_c2

private lemma transfer (k x : ℕ) (g : Gaps) :
    replicate k x ++ x :: g = x :: (replicate k x ++ g) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [replicate_succ, cons_append, ih]

private lemma skipOnes (f : Gaps → Gaps → ℚ) (k : ℕ) (l g : Gaps) :
    scan f l (replicate k 1 ++ g) = scan f (replicate k 1 ++ l) g := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [replicate_succ, cons_append, scan, if_neg (by decide), zero_add, ih,
      transfer, cons_append]

private def Loses (P : Gaps → ℚ) : Prop :=
  ∀ (k : ℕ) (t : Gaps), P (replicate k 1 ++ 0 :: t) = 0

private lemma pushLoss {P : Gaps → ℚ} (h : Loses P)
    (k : ℕ) (l t : Gaps) : push P t (l ++ 0 :: replicate k 1) = 0 := by
  induction l generalizing t with
  | nil =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [nil_append, replicate_succ, push, reverse_replicate]
      exact h _ _
  | cons a l ih =>
    cases a with
    | zero => exact ih _
    | succ a =>
      simp only [cons_append, push, reverse_append, reverse_cons, reverse_replicate,
        append_assoc, cons_append, nil_append]
      exact h _ _

private lemma scanLoss {P : Gaps → ℚ} (h : Loses P) (k : ℕ) (l g : Gaps) :
    scan (step P) (l ++ 0 :: replicate k 1) g = 0 := by
  induction g generalizing l with
  | nil => rfl
  | cons a g ih =>
    rw [scan, step, pushLoss h, ite_self, zero_add]
    exact ih (a :: l)

private lemma blocked (d : ℕ) : Loses (finish d) := by
  induction d with
  | zero =>
    intro k t
    simp [finish]
  | succ d ih =>
    intro k t
    erw [finish, if_pos (by simp), skipOnes, append_nil, scan, if_pos rfl,
      scanLoss ih k [] t, add_zero, step]
    cases k with
    | zero => simp [push]
    | succ k =>
      simp only [replicate_succ, push, reverse_replicate]
      rw [ih k, zero_div]

private lemma pushZeros (P : Gaps → ℚ) (j : ℕ) (l t : Gaps) :
    push P t (replicate j 0 ++ l) = push P (replicate j 0 ++ t) l := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [replicate_succ, cons_append, push, ih, transfer, cons_append]

private lemma late (d k j r : ℕ) :
    scan (step (finish d)) (replicate (j+1) 0 ++ 2 :: replicate k 1)
      (replicate r 0) = 0 := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    erw [replicate_succ (n := r), scan, if_pos rfl, step, pushZeros, push,
      reverse_replicate, replicate_succ (n := j), cons_append, transfer,
      blocked d (k+1), zero_add]
    exact ih (j+1)

private lemma noHoles (r : ℕ) : consume (replicate r 0) = replicate r 0 := by
  induction r <;> simp_all [replicate_succ, consume]

private lemma countChoices (k r : ℕ) :
    (replicate k 1 ++ 2 :: replicate r 0).count 0 = r := by
  simp [List.count_append, List.count_replicate]

private lemma factor (r : ℕ) :
    1 / (r.factorial : ℚ) / ((r+1 : ℕ) : ℚ) = 1 / ((r+1).factorial : ℚ) := by
  rw [div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma residual (r d k : ℕ) (hr : r ≤ d) :
    finish d (replicate k 1 ++ 2 :: replicate r 0) = 1 / (r.factorial : ℚ) := by
  induction r generalizing d k with
  | zero =>
    cases d <;> simp [finish, mem_replicate]
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      erw [finish, if_pos (by simp [replicate_succ]), countChoices, skipOnes, append_nil,
        scan, if_neg (by decide), zero_add, replicate_succ (n := r), scan,
        if_pos rfl, late d k 0 r, add_zero, step, push, reverse_replicate,
        noHoles, transfer]
      erw [ih d (k+1) (by omega), factor]

private lemma otherFirst (d r j : ℕ) :
    scan (fun l t => finish d (l.reverse ++ 2 :: t))
      (replicate (j+1) 0) (replicate r 0) = 0 := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    erw [replicate_succ (n := r), scan, if_pos rfl, reverse_replicate,
      replicate_succ, cons_append, blocked d 0, zero_add]
    exact ih (j+1)

private lemma parents (r : ℕ) (p : ℕ → ℕ) (hp : tree21 r p)
    (i : ℕ) (hi : 1 ≤ i) (hr : i ≤ r+1) : p i = pathParents i := by
  unfold pathParents
  by_cases h : i ≤ 2
  · rw [if_pos h]
    have := hp.1 i hi hr
    omega
  rw [if_neg h]
  obtain ⟨j,hj,hjr,hp'⟩ := hp.2 (i-1) (by omega) (by omega)
  by_cases e : j = i
  · exact e ▸ hp'
  have hj' := parents r p hp j (by omega) hjr
  rw [pathParents, if_neg (by omega)] at hj'
  omega
termination_by r+1-i
decreasing_by omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_11067_c2.main := by
  intro r
  refine ⟨?_, ?_, fun p hp => parents r p hp⟩
  · intro d hd
    erw [extreme, replicate_succ, scan, if_pos rfl, otherFirst d r 0,
      add_zero, reverse_nil, nil_append, residual r d 0 hd, factor]
  · constructor
    · intro i hi _
      unfold pathParents
      split <;> omega
    · intro j hj hr
      refine ⟨j+1, by omega, by omega, ?_⟩
      rw [pathParents, if_neg (by omega)]
      omega
