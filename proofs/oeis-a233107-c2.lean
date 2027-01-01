import OMAStatements.S_oeis_a233107_c2
import Mathlib

/-
Route. An array is its list of rows. `Q prev s1 s2 B` states the entry's conditions for the rows
`B` below a row `prev`, with flags `s1`, `s2` for a 1, a 2 seen before them. `hardin_iff` turns
the entry's conditions into `Q` with no row above and no flag set; `Q_succ` splits off the first
row, so that `ok_iff` and `valid_iff` show by induction that the scan `valid` accepts exactly
these row lists. `card_eq`: the number of the arrays is `a n`. The closed form and the g.f. for
`a` are the former edition's proof (proofs/oeis-a233107.lean on upstream main, landed by
@Cameron-Lyons with site receipt 181238 after @jleguina's first proof in PR 24825), copied with
credit; its heartbeat option line is dropped.
-/

namespace OMA.P_oeis_a233107_c2

open OMA.S_oeis_a233107_c2 PowerSeries

/-- Some entry before cell (i, j) of `B` in row major order has value `v`, or the flag `s` is
set. -/
def Seen {m : ℕ} (B : Fin m → Fin 2 → Fin 6) (v : ℕ) (s : Bool) (i : Fin m) (j : Fin 2) : Prop :=
  s = true ∨ ∃ i' : Fin m, ∃ j' : Fin 2, ((i' : ℕ) < i ∨ (i' = i ∧ (j' : ℕ) < j)) ∧ (B i' j' : ℕ) = v

/-- The entry's conditions on the rows `B` below the row `prev`, with the flags `s1`, `s2`. -/
def Q {m : ℕ} (prev : Option (Fin 6 × Fin 6)) (s1 s2 : Bool) (B : Fin m → Fin 2 → Fin 6) : Prop :=
  (∀ i, (B i 0 : ℕ) + B i 1 ≠ 5) ∧
  (∀ i i' : Fin m, (i' : ℕ) = i + 1 → ∀ j, (B i j : ℕ) + B i' j ≠ 5) ∧
  (∀ i : Fin m, (i : ℕ) = 0 → ∀ r, prev = some r → (B i 0 : ℕ) + r.1 ≠ 5 ∧ (B i 1 : ℕ) + r.2 ≠ 5) ∧
  (∀ i j, ((B i j : ℕ) = 2 ∨ (B i j : ℕ) = 3 ∨ (B i j : ℕ) = 4) → Seen B 1 s1 i j) ∧
  (∀ i j, (B i j : ℕ) = 3 → Seen B 2 s2 i j)

lemma fin2_cases : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide

lemma cellOk_iff (c : Fin 6) (s1 s2 : Bool) : cellOk c s1 s2 = true ↔
    ((((c : ℕ) = 2 ∨ (c : ℕ) = 3 ∨ (c : ℕ) = 4) → s1 = true) ∧ ((c : ℕ) = 3 → s2 = true)) := by
  revert c s1 s2; decide

lemma seen_zero0 {m : ℕ} (B : Fin (m + 1) → Fin 2 → Fin 6) (v : ℕ) (s : Bool) :
    Seen B v s 0 0 ↔ s = true := by
  unfold Seen
  constructor
  · rintro (h | ⟨i', j', hb, _⟩)
    · exact h
    · simp at hb
  · exact Or.inl

lemma seen_zero1 {m : ℕ} (B : Fin (m + 1) → Fin 2 → Fin 6) (v : ℕ) (s : Bool) :
    Seen B v s 0 1 ↔ (s || decide ((B 0 0 : ℕ) = v)) = true := by
  unfold Seen
  rw [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨i', j', hb, hv⟩)
    · exact Or.inl h
    · right
      have hi : i' = 0 := by
        rcases hb with hb | hb
        · simp at hb
        · exact hb.1
      have hj : j' = 0 := by
        rcases hb with hb | hb
        · simp at hb
        · exact Fin.ext (by have := hb.2; simp at this; omega)
      subst hi hj
      exact hv
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨0, 0, Or.inr ⟨rfl, by simp⟩, h⟩

lemma seen_succ {m : ℕ} (B : Fin (m + 1) → Fin 2 → Fin 6) (v : ℕ) (s : Bool) (k : Fin m)
    (j : Fin 2) :
    Seen B v s k.succ j ↔
      Seen (fun i => B i.succ) v (s || decide ((B 0 0 : ℕ) = v) || decide ((B 0 1 : ℕ) = v)) k j := by
  unfold Seen
  constructor
  · rintro (h | ⟨i', j', hb, hv⟩)
    · left; simp [h]
    · induction i' using Fin.cases with
      | zero =>
        left
        rcases fin2_cases j' with rfl | rfl <;> simp [hv]
      | succ k' =>
        right
        refine ⟨k', j', ?_, hv⟩
        simpa [Fin.succ_inj] using hb
  · rintro (h | ⟨i', j', hb, hv⟩)
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr ⟨0, 0, Or.inl (by simp), h⟩
      · exact Or.inr ⟨0, 1, Or.inl (by simp), h⟩
    · right
      refine ⟨i'.succ, j', ?_, hv⟩
      simpa [Fin.succ_inj] using hb

lemma Q_succ {m : ℕ} (prev : Option (Fin 6 × Fin 6)) (s1 s2 : Bool)
    (B : Fin (m + 1) → Fin 2 → Fin 6) :
    Q prev s1 s2 B ↔
      (((B 0 0 : ℕ) + B 0 1 ≠ 5 ∧
          (∀ r, prev = some r → (B 0 0 : ℕ) + r.1 ≠ 5 ∧ (B 0 1 : ℕ) + r.2 ≠ 5) ∧
          cellOk (B 0 0) s1 s2 = true ∧
          cellOk (B 0 1) (s1 || decide ((B 0 0 : ℕ) = 1)) (s2 || decide ((B 0 0 : ℕ) = 2)) = true) ∧
        Q (some (B 0 0, B 0 1)) (s1 || decide ((B 0 0 : ℕ) = 1) || decide ((B 0 1 : ℕ) = 1))
          (s2 || decide ((B 0 0 : ℕ) = 2) || decide ((B 0 1 : ℕ) = 2)) (fun i => B i.succ)) := by
  unfold Q
  rw [cellOk_iff, cellOk_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨h1 0, fun r hr => h3 0 rfl r hr, ⟨fun hx => ?_, fun hx => ?_⟩, ⟨fun hx => ?_, fun hx => ?_⟩⟩,
      fun i => h1 i.succ, fun i i' hi j => h2 i.succ i'.succ (by simp [hi]) j, ?_,
      fun i j hx => (seen_succ B 1 s1 i j).1 (h4 i.succ j hx),
      fun i j hx => (seen_succ B 2 s2 i j).1 (h5 i.succ j hx)⟩
    · exact (seen_zero0 B 1 s1).1 (h4 0 0 hx)
    · exact (seen_zero0 B 2 s2).1 (h5 0 0 hx)
    · exact (seen_zero1 B 1 s1).1 (h4 0 1 hx)
    · exact (seen_zero1 B 2 s2).1 (h5 0 1 hx)
    · intro i hi r hr
      simp only [Option.some.injEq] at hr
      subst hr
      have e0 := h2 0 i.succ (by simp [hi]) 0
      have e1 := h2 0 i.succ (by simp [hi]) 1
      dsimp only
      constructor <;> omega
  · rintro ⟨⟨r1, r2, ⟨c1, c2⟩, ⟨c3, c4⟩⟩, t1, t2, t3, t4, t5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact r1
      | succ k => exact t1 k
    · intro i i' hi j
      induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero => simp at hi
        | succ k' =>
          have h := t3 k' (by simpa using hi) (B 0 0, B 0 1) rfl
          rcases fin2_cases j with rfl | rfl
          · have := h.1; simp only at this; omega
          · have := h.2; simp only at this; omega
      | succ k =>
        induction i' using Fin.cases with
        | zero => simp at hi
        | succ k' => exact t2 k k' (by simpa using hi) j
    · intro i hi r hr
      induction i using Fin.cases with
      | zero => exact r2 r hr
      | succ k => simp at hi
    · intro i j hx
      induction i using Fin.cases with
      | zero =>
        rcases fin2_cases j with rfl | rfl
        · exact (seen_zero0 B 1 s1).2 (c1 hx)
        · exact (seen_zero1 B 1 s1).2 (c3 hx)
      | succ k => exact (seen_succ B 1 s1 k j).2 (t4 k j hx)
    · intro i j hx
      induction i using Fin.cases with
      | zero =>
        rcases fin2_cases j with rfl | rfl
        · exact (seen_zero0 B 2 s2).2 (c2 hx)
        · exact (seen_zero1 B 2 s2).2 (c4 hx)
      | succ k => exact (seen_succ B 2 s2 k j).2 (t5 k j hx)

lemma Q_zero (prev : Option (Fin 6 × Fin 6)) (s1 s2 : Bool) (B : Fin 0 → Fin 2 → Fin 6) :
    Q prev s1 s2 B := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> exact i.elim0

theorem ok_iff : ∀ (m : ℕ) (B : Fin m → Fin 2 → Fin 6) (pu pv : Fin 6) (s1 s2 : Bool),
    ok pu pv s1 s2 (List.ofFn (fun i => (B i 0, B i 1))) = true ↔ Q (some (pu, pv)) s1 s2 B
  | 0, B, pu, pv, s1, s2 => by
    simp only [List.ofFn_zero, ok, true_iff]
    exact Q_zero _ _ _ B
  | m + 1, B, pu, pv, s1, s2 => by
    rw [List.ofFn_succ, Q_succ]
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq]
    rw [ok_iff m (fun i => B i.succ)]
    simp only [Option.some.injEq, forall_eq']
    tauto

theorem valid_iff : ∀ (m : ℕ) (B : Fin m → Fin 2 → Fin 6),
    valid (List.ofFn (fun i => (B i 0, B i 1))) = true ↔
      (∀ i : Fin m, (i : ℕ) = 0 → B i 0 = 0) ∧ Q none false false B
  | 0, B => by
    simp only [List.ofFn_zero, valid, true_iff]
    exact ⟨fun i => i.elim0, Q_zero _ _ _ B⟩
  | m + 1, B => by
    rw [List.ofFn_succ, Q_succ]
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Bool.false_or]
    rw [ok_iff m (fun i => B i.succ)]
    have hT : (∀ i : Fin (m + 1), (i : ℕ) = 0 → B i 0 = 0) ↔ B 0 0 = 0 := by
      constructor
      · intro h; exact h 0 rfl
      · intro h i hi
        have : i = 0 := Fin.ext hi
        subst this; exact h
    rw [hT]
    simp only [reduceCtorEq, false_implies, implies_true, true_and]
    tauto

lemma e0 : ∀ c : Fin 6, c = 0 ↔ (c : ℕ) = 0 := by decide
lemma e1 : ∀ c : Fin 6, c = 1 ↔ (c : ℕ) = 1 := by decide
lemma e2 : ∀ c : Fin 6, c = 2 ↔ (c : ℕ) = 2 := by decide
lemma e3 : ∀ c : Fin 6, c = 3 ↔ (c : ℕ) = 3 := by decide
lemma e4 : ∀ c : Fin 6, c = 4 ↔ (c : ℕ) = 4 := by decide

theorem hardin_iff {n : ℕ} (x : Fin n → Fin 2 → Fin 6) :
    Hardin x ↔ (∀ i : Fin n, (i : ℕ) = 0 → x i 0 = 0) ∧ Q none false false x := by
  unfold Hardin Q Seen Adjacent Before
  constructor
  · rintro ⟨hA, hT, h1, h2⟩
    refine ⟨fun i hi => hT (i, 0) hi rfl, fun i => ?_, fun i i' hi j => ?_, ?_, fun i j hx => ?_,
      fun i j hx => ?_⟩
    · have h := hA (i, 0) (i, 1) (Or.inl ⟨rfl, Or.inl rfl⟩)
      have b0 := (x i 0).isLt
      have b1 := (x i 1).isLt
      simp only at h
      omega
    · have h := hA (i, j) (i', j) (Or.inr ⟨rfl, Or.inl hi.symm⟩)
      have b0 := (x i j).isLt
      have b1 := (x i' j).isLt
      simp only at h
      omega
    · intro i _ r hr
      exact absurd hr (by simp)
    · right
      rw [← e2, ← e3, ← e4] at hx
      obtain ⟨p, hb, hp⟩ := h1 (i, j) hx
      exact ⟨p.1, p.2, hb, (e1 _).1 hp⟩
    · right
      rw [← e3] at hx
      obtain ⟨p, hb, hp⟩ := h2 (i, j) hx
      exact ⟨p.1, p.2, hb, (e2 _).1 hp⟩
  · rintro ⟨hT, q1, q2, _, q4, q5⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      simp only at h ⊢
      rcases h with ⟨hii, hj⟩ | ⟨hjj, hi⟩
      · subst hii
        have hq := q1 i
        have b0 := (x i 0).isLt
        have b1 := (x i 1).isLt
        have : (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) := by revert j j'; decide
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · subst hjj
        have b0 := (x i j).isLt
        have b1 := (x i' j).isLt
        rcases hi with hi | hi
        · have := q2 i i' hi.symm j
          omega
        · have := q2 i' i hi.symm j
          omega
    · rintro ⟨i, j⟩ hi hj
      simp only at hi hj ⊢
      have : j = 0 := Fin.ext hj
      subst this
      exact hT i hi
    · rintro ⟨i, j⟩ hx
      simp only at hx ⊢
      rw [e2, e3, e4] at hx
      rcases q4 i j hx with h | ⟨i', j', hb, hv⟩
      · exact absurd h (by simp)
      · exact ⟨(i', j'), hb, (e1 _).2 hv⟩
    · rintro ⟨i, j⟩ hx
      simp only at hx ⊢
      rw [e3] at hx
      rcases q5 i j hx with h | ⟨i', j', hb, hv⟩
      · exact absurd h (by simp)
      · exact ⟨(i', j'), hb, (e2 _).2 hv⟩

/-- The arrays of the entry are counted by `a`. -/
theorem card_eq (n : ℕ) : (hardinArrays n).card = a n := by
  unfold hardinArrays a
  refine Finset.card_equiv (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv _)) ?_
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hardin_iff, ← valid_iff]
  rfl

/-! The former edition's proof of the closed form and the g.f. (proofs/oeis-a233107.lean on
upstream main: @Cameron-Lyons, site receipt 181238, after @jleguina's PR 24825), copied with
credit. -/

/-- The continuations by m rows of the scan from the state (pu, pv, s1, s2). -/
def N (pu pv : Fin 6) (s1 s2 : Bool) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 6 × Fin 6, if ok pu pv s1 s2 (List.ofFn y) = true then 1 else 0

theorem sum_cons (m : ℕ) (f : List (Fin 6 × Fin 6) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 6 × Fin 6, f (List.ofFn x) =
      ∑ c : Fin 6 × Fin 6, ∑ y : Fin m → Fin 6 × Fin 6, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
  simp [List.ofFn_succ]

theorem N_zero (pu pv : Fin 6) (s1 s2 : Bool) : N pu pv s1 s2 0 = 1 := by
  simp [N, ok]

/-- The condition on one row c below the row (pu, pv), without the rest of the scan. -/
def row (pu pv : Fin 6) (s1 s2 : Bool) (c : Fin 6 × Fin 6) : Bool :=
  decide (c.1.val + pu.val ≠ 5) && decide (c.2.val + pv.val ≠ 5) &&
    decide (c.1.val + c.2.val ≠ 5) && cellOk c.1 s1 s2 &&
    cellOk c.2 (s1 || decide (c.1.val = 1)) (s2 || decide (c.1.val = 2))

theorem N_succ (pu pv : Fin 6) (s1 s2 : Bool) (m : ℕ) :
    N pu pv s1 s2 (m + 1) = ∑ c : Fin 6 × Fin 6,
      if row pu pv s1 s2 c = true then
        N c.1 c.2 (s1 || decide (c.1.val = 1) || decide (c.2.val = 1))
          (s2 || decide (c.1.val = 2) || decide (c.2.val = 2)) m else 0 := by
  have h := sum_cons m (fun l => if ok pu pv s1 s2 l = true then 1 else 0)
  unfold N
  rw [h]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : row pu pv s1 s2 c = true
  · rw [if_pos hc]
    apply Finset.sum_congr rfl
    intro y _
    simp only [row] at hc
    simp only [ok, hc, Bool.true_and]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro y _
    have hc' := Bool.eq_false_iff.mpr hc
    simp only [row] at hc'
    have hk : ok pu pv s1 s2 (c :: List.ofFn y) = false := by
      simp only [ok, hc', Bool.false_and]
    simp [hk]

-- Reachability only needs the letters allowed by the two flags and
-- the restriction on a single horizontal pair.
def reach (x y : Fin 6) (s t : Bool) := decide (x.val + y.val ≠ 5) &&
  if s then t || decide (x ≠ 2 ∧ x ≠ 3 ∧ y ≠ 2 ∧ y ≠ 3)
  else !t && decide (x = 0 ∧ y = 0)

/-- An admissible row leads from a reachable state to a reachable state. -/
lemma reach_step : ∀ (pu pv : Fin 6) (s1 s2 : Bool) (c : Fin 6 × Fin 6), reach pu pv s1 s2 = true →
    row pu pv s1 s2 c = true →
    reach c.1 c.2 (s1 || decide (c.1.val = 1) || decide (c.2.val = 1))
      (s2 || decide (c.1.val = 2) || decide (c.2.val = 2)) = true := by
  decide +kernel

def W : ℕ → Fin 6 → Fin 6 → Bool → Bool → ℕ
  | 0 => fun _ _ _ _ => 1
  | m+1 => fun x y s t => ∑ c : Fin 6 × Fin 6, if row x y s t c then
      W m c.1 c.2 (s || decide (c.1.val = 1) || decide (c.2.val = 1))
        (t || decide (c.1.val = 2) || decide (c.2.val = 2)) else 0

lemma NW (x y : Fin 6) (s t : Bool) (m : ℕ) : N x y s t m = W m x y s t := by
  induction m generalizing x y s t with
  | zero => rw [N_zero];rfl
  | succ m ih => rw [N_succ,W];simp only [ih]

theorem N_rec (m : ℕ) : ∀ (pu pv : Fin 6) (s1 s2 : Bool), reach pu pv s1 s2 = true →
    (N pu pv s1 s2 (m + 3) : ℤ) =
      29 * N pu pv s1 s2 (m + 2) - 175 * N pu pv s1 s2 (m + 1) + 147 * N pu pv s1 s2 m := by
  induction m with
  | zero =>
    simp only [NW]
    decide +kernel
  | succ m ih =>
    intro pu pv s1 s2 hr
    rw [N_succ pu pv s1 s2 (m + 3), N_succ pu pv s1 s2 (m + 2), N_succ pu pv s1 s2 (m + 1),
      N_succ pu pv s1 s2 m]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs with hc
    · exact ih _ _ _ _ (reach_step pu pv s1 s2 c hr hc)
    · simp

/-- The first row, without the rest of the scan. -/
def first (c : Fin 6 × Fin 6) : Bool :=
  decide (c.1 = 0) && decide (c.1.val + c.2.val ≠ 5) && cellOk c.1 false false &&
    cellOk c.2 (decide (c.1.val = 1)) (decide (c.1.val = 2))

theorem a_succ (n : ℕ) : a (n + 1) = ∑ c : Fin 6 × Fin 6,
    if first c = true then
      N c.1 c.2 (decide (c.1.val = 1) || decide (c.2.val = 1))
        (decide (c.1.val = 2) || decide (c.2.val = 2)) n else 0 := by
  have h := sum_cons n (fun l => if valid l = true then 1 else 0)
  unfold a
  rw [Finset.card_filter, h]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : first c = true
  · rw [if_pos hc]
    unfold N
    apply Finset.sum_congr rfl
    intro y _
    simp only [first] at hc
    simp only [valid, hc, Bool.true_and]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro y _
    have hc' := Bool.eq_false_iff.mpr hc
    simp only [first] at hc'
    have hk : valid (c :: List.ofFn y) = false := by
      simp only [valid, hc', Bool.false_and]
    simp [hk]

/-- An admissible first row leads to a reachable state. -/
lemma reach_first : ∀ c : Fin 6 × Fin 6, first c = true →
    reach c.1 c.2 (decide (c.1.val = 1) || decide (c.2.val = 1))
      (decide (c.1.val = 2) || decide (c.2.val = 2)) = true := by
  decide +kernel

/-- The recurrence of a, for n >= 4. -/
theorem a_rec (m : ℕ) : (a (m + 4) : ℤ) = 29 * a (m + 3) - 175 * a (m + 2) + 147 * a (m + 1) := by
  rw [a_succ (m + 3), a_succ (m + 2), a_succ (m + 1), a_succ m]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  split_ifs with hc
  · exact N_rec m _ _ _ _ (reach_first c hc)
  · simp

lemma values : a 1 = 2 ∧ a 2 = 19 ∧ a 3 = 313 := by
  refine ⟨?_,?_,?_⟩ <;> rw [a_succ] <;> simp only [NW] <;> decide +kernel

/-- Barker's closed form, for n >= 1. -/
theorem closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (105 + 18 * 7 ^ n + 5 * 21 ^ n) / 168 := by
  obtain ⟨v1, v2, v3⟩ := values
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with h4 | h4
    · interval_cases n
      · rw [v1]; norm_num
      · rw [v2]; norm_num
      · rw [v3]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have h := a_rec m
      have h' : (a (m + 4) : ℚ) = 29 * a (m + 3) - 175 * a (m + 2) + 147 * a (m + 1) := by
        exact_mod_cast h
      rw [h', ih (m + 3) (by omega) (by omega), ih (m + 2) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega)]
      ring

/-- Barker's g.f., as A(x) (1 - x)(1 - 7x)(1 - 21x) = x(2 - 7x)(1 - 16x) in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * ((1 - X) * (1 - 7 * X) * (1 - 21 * X)) =
    X * (2 - 7 * X) * (1 - 16 * X) := by
  obtain ⟨a1, a2, a3⟩ := values
  ring_nf
  ext (_|_|_|_|m) <;>
    simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_X,
      Nat.add_assoc, a1, a2, a3] <;> norm_num
  have h := a_rec m
  omega

end OMA.P_oeis_a233107_c2

open OMA.P_oeis_a233107_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233107_c2.main := ⟨card_eq, closed, gf⟩
