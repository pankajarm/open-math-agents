import OMAStatements.S_oeis_a297964_c2
import Mathlib

-- Conjunct (i): the merged parent proof of oeis-a297964 (credited on the site to @jeanibarz,
-- PR #84640, the latest credit record), copied verbatim below except that its `open` line names
-- this edition's statement namespace OMA.S_oeis_a297964_c2 (where `IsSol` and `d` are copied
-- unchanged); its final theorem is used as `OMA.P_oeis_a297964.main_proof`.
-- Conjuncts (ii) existence and (iii) uniqueness are this edition's own (namespace A297964c2Proof);
-- they use no lemma of the parent proof. Their skeleton is adapted from the accepted
-- oeis-a294556-c2 edition.

/-!
# A297964: every integer occurs infinitely often, and consecutive terms differ by at most 1

Write `a(n) = b(n-1) + 2 b(n-2)` with `b` the increasing complement of `a`.

* Gaps. Consecutive terms of `b` differ by 1 or 2 and two gaps of 2 never follow each other, since
  consecutive terms of `a` differ by at least 3. Hence `a(n) - a(n-1)` is 3, 4 or 5, which is the
  second claim.
* Self-similarity. The first term of `b` after `a(j)` has index `a(j) - j - 1`. Reading the
  recurrence at the indices `a(j) - j` and `a(j) - j + 1` gives `a(a(j) - j) = 3 a(j) - 1` and
  `a(a(j) - j + 1) = 3 a(j) + 4`, that is `d(a(j) - j) = -1 - d(j)` and `d(a(j) - j + 1) = -d(j)`
  for `d(n) = a(n) - 4n`.
* So from a value `v` of `d` one reaches `-1 - v` and then `v + 1`: `d` is unbounded in both
  directions. As `|d(n)| <= n + 2`, large values occur at large indices, and a sequence moving by
  steps of at most 1 passes through every integer between a high and a later low value.
-/

namespace OMA.P_oeis_a297964

open OMA.S_oeis_a297964_c2

/-- The hypotheses of `IsSol` in a convenient form. -/
structure Sol (a b : ℕ → ℕ) : Prop where
  ha : StrictMono a
  hb : StrictMono b
  hdisj : ∀ z, z ∈ Set.range a → z ∉ Set.range b
  hmem : ∀ z, 1 ≤ z → z ∈ Set.range a ∨ z ∈ Set.range b
  a0 : a 0 = 1
  a1 : a 1 = 2
  b0 : b 0 = 3
  hrec : ∀ m, a (m + 2) = b (m + 1) + 2 * b m

variable {a b : ℕ → ℕ}

theorem sol_of_isSol (h : IsSol a b) : Sol a b := by
  obtain ⟨ha, hb, hdisj, hunion, a0, a1, b0, hrec⟩ := h
  refine ⟨ha, hb, fun z hz => Set.disjoint_left.mp hdisj hz, ?_, a0, a1, b0, ?_⟩
  · intro z hz
    have hz' : z ∈ Set.range a ∪ Set.range b := by rw [hunion]; exact hz
    exact hz'
  · grind

/-- The successor of `b k` in the range of `b`. -/
theorem next_b (hb : StrictMono b) {k x y : ℕ} (hx : b k = x) (hy : y ∈ Set.range b)
    (hgap : ∀ z, x < z → z < y → z ∉ Set.range b) (hxy : x < y := by omega) : b (k + 1) = y := by
  obtain ⟨j, rfl⟩ := hy
  have hkj : k < j := hb.lt_iff_lt.mp (by rw [hx]; exact hxy)
  have h1 : b (k + 1) ≤ b j := hb.monotone (by omega)
  have h2 : x < b (k + 1) := by rw [← hx]; exact hb (by omega)
  by_contra hne
  exact hgap (b (k + 1)) h2 (lt_of_le_of_ne h1 hne) ⟨k + 1, rfl⟩

theorem not_range_between {f : ℕ → ℕ} (hf : StrictMono f) {i z : ℕ} (h1 : f i < z := by omega)
    (h2 : z < f (i + 1) := by omega) : z ∉ Set.range f := by
  rintro ⟨j, rfl⟩
  have := hf.lt_iff_lt.mp h1
  have := hf.lt_iff_lt.mp h2
  omega

/-- Consecutive terms of `a` (from index 1 on) differ by at least 3. -/
theorem a_gap (s : Sol a b) : ∀ n, 1 ≤ n → a n + 3 ≤ a (n + 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m
  · have h : a 2 = b 1 + 2 * b 0 := s.hrec 0
    have hb1 : b 0 < b 1 := s.hb (by norm_num)
    have h1 := s.a1
    have h0 := s.b0
    show a 1 + 3 ≤ a 2
    omega
  · have h1 : a (m + 3) = b (m + 2) + 2 * b (m + 1) := s.hrec (m + 1)
    have h2 : a (m + 2) = b (m + 1) + 2 * b m := s.hrec m
    have hb1 : b m < b (m + 1) := s.hb (by omega)
    have hb2 : b (m + 1) < b (m + 2) := s.hb (by omega)
    show a (m + 2) + 3 ≤ a (m + 3)
    omega

/-- Between `a i` and `a (i+1)` the sequence `b` runs through consecutive integers. -/
theorem inner (s : Sol a b) {i m : ℕ} (hm : b m = a i + 1) :
    ∀ t, a i + 1 + t < a (i + 1) → b (m + t) = a i + 1 + t := by
  intro t
  induction t with
  | zero => intro _; exact hm
  | succ t ih =>
    intro ht
    have h := ih (by omega)
    have hy : a i + 1 + t + 1 ∈ Set.range b := by
      rcases s.hmem (a i + 1 + t + 1) (by omega) with h' | h'
      · exact absurd h' (not_range_between s.ha (i := i))
      · exact h'
    exact next_b s.hb h hy (fun z hz1 hz2 => absurd hz2 (by omega))

theorem step (s : Sol a b) {i m0 : ℕ} (hi : 1 ≤ i) (h0 : m0 + i + 1 = a i)
    (hb0 : b m0 = a i + 1) :
    ∃ m, m + (i + 1) + 2 = a (i + 1) ∧ b m + 1 = a (i + 1) ∧ b (m + 1) = a (i + 1) + 1 ∧
      b (m + 2) = a (i + 1) + 2 := by
  have hg := a_gap s i hi
  have hg2 := a_gap s (i + 1) (by omega)
  obtain ⟨T, hT⟩ : ∃ T, a i + 2 + T = a (i + 1) := ⟨a (i + 1) - a i - 2, by omega⟩
  have h1 := inner s hb0 T (by omega)
  have h2 : b (m0 + T + 1) = a (i + 1) + 1 := by
    have hy : a (i + 1) + 1 ∈ Set.range b := by
      rcases s.hmem (a (i + 1) + 1) (by omega) with h' | h'
      · exact absurd h' (not_range_between s.ha (i := i + 1))
      · exact h'
    refine next_b s.hb h1 hy (fun z hz1 hz2 => ?_)
    have hz : z = a (i + 1) := by omega
    rw [hz]
    exact s.hdisj _ ⟨i + 1, rfl⟩
  have h3 : b (m0 + T + 1 + 1) = a (i + 1) + 2 := by
    have hy : a (i + 1) + 2 ∈ Set.range b := by
      rcases s.hmem (a (i + 1) + 2) (by omega) with h' | h'
      · exact absurd h' (not_range_between s.ha (i := i + 1))
      · exact h'
    exact next_b s.hb h2 hy (fun z hz1 hz2 => absurd hz2 (by omega))
  exact ⟨m0 + T, by omega, by omega, h2, h3⟩

theorem B (s : Sol a b) : ∀ i, 1 ≤ i → ∃ m0, m0 + i + 1 = a i ∧ b m0 = a i + 1 := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact ⟨0, by rw [s.a1], by rw [s.b0, s.a1]⟩
  | succ i hi ih =>
    obtain ⟨m0, h0, hb0⟩ := ih
    obtain ⟨m, hm, _, hm1, _⟩ := step s hi h0 hb0
    exact ⟨m + 1, by omega, hm1⟩

/-- The self-similarity: `a (a j - j) = 3 a j - 1` and `a (a j - j + 1) = 3 a j + 4`. -/
theorem R (s : Sol a b) : ∀ j, 2 ≤ j →
    ∃ n, 2 ≤ n ∧ n + j = a j ∧ a n + 1 = 3 * a j ∧ a (n + 1) = 3 * a j + 4 := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨m0, h0, hb0⟩ := B s i (by omega)
  obtain ⟨m, hm, hm0, hm1, hm2⟩ := step s (by omega) h0 hb0
  have r1 : a (m + 2) = b (m + 1) + 2 * b m := s.hrec m
  have r2 : a (m + 2 + 1) = b (m + 2) + 2 * b (m + 1) := s.hrec (m + 1)
  exact ⟨m + 2, by omega, by omega, by omega, by omega⟩

theorem dR (s : Sol a b) : ∀ j, 2 ≤ j →
    ∃ n, 2 ≤ n ∧ d a n = -1 - d a j ∧ d a (n + 1) = - d a j := by
  intro j hj
  obtain ⟨n, hn, h1, h2, h3⟩ := R s j hj
  refine ⟨n, hn, ?_, ?_⟩
  · unfold d; omega
  · unfold d; push_cast; omega

theorem b_ge (s : Sol a b) (k : ℕ) : 3 ≤ b k := by
  have h := s.hb.monotone (Nat.zero_le k)
  rw [s.b0] at h
  exact h

theorem a_close (s : Sol a b) {p q : ℕ} (hp : p ∈ Set.range a) (hq : q ∈ Set.range a)
    (h3 : 3 ≤ p := by omega) (hpq : p < q := by omega) (hq3 : q < p + 3 := by omega) : False := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  have hij : i < j := s.ha.lt_iff_lt.mp hpq
  have hi : 1 ≤ i := by
    by_contra h
    have h0 : i = 0 := by omega
    rw [h0, s.a0] at h3
    omega
  have h1 := a_gap s i hi
  have h2 := s.ha.monotone (show i + 1 ≤ j by omega)
  omega

theorem b_gap_le (s : Sol a b) (k : ℕ) : b (k + 1) ≤ b k + 2 := by
  by_contra h
  have h3 := b_ge s k
  have n1 : b k + 1 ∉ Set.range b := not_range_between s.hb (i := k)
  have n2 : b k + 2 ∉ Set.range b := not_range_between s.hb (i := k)
  have m1 := (s.hmem (b k + 1) (by omega)).resolve_right n1
  have m2 := (s.hmem (b k + 2) (by omega)).resolve_right n2
  exact a_close s m1 m2

theorem b_no_two (s : Sol a b) (k : ℕ) (h1 : b (k + 1) = b k + 2)
    (h2 : b (k + 1 + 1) = b (k + 1) + 2) : False := by
  have h3 := b_ge s k
  have n1 : b k + 1 ∉ Set.range b := not_range_between s.hb (i := k)
  have n2 : b k + 3 ∉ Set.range b := not_range_between s.hb (i := k + 1)
  have m1 := (s.hmem (b k + 1) (by omega)).resolve_right n1
  have m2 := (s.hmem (b k + 3) (by omega)).resolve_right n2
  exact a_close s m1 m2

/-- Consecutive differences of `d` lie in `{-1, 0, 1}` from index 3 on. -/
theorem diff (s : Sol a b) (k : ℕ) :
    -1 ≤ d a (k + 3) - d a (k + 2) ∧ d a (k + 3) - d a (k + 2) ≤ 1 := by
  have r1 : a (k + 2) = b (k + 1) + 2 * b k := s.hrec k
  have r2 : a (k + 3) = b (k + 1 + 1) + 2 * b (k + 1) := s.hrec (k + 1)
  have g1 := b_gap_le s k
  have g2 := b_gap_le s (k + 1)
  have l1 : b k < b (k + 1) := s.hb (by omega)
  have l2 : b (k + 1) < b (k + 1 + 1) := s.hb (by omega)
  have key : a (k + 2) + 3 ≤ a (k + 3) ∧ a (k + 3) ≤ a (k + 2) + 5 := by
    constructor
    · omega
    · by_contra hc
      exact b_no_two s k (by omega) (by omega)
  unfold d
  push_cast
  omega

theorem bound2 (s : Sol a b) : ∀ k : ℕ,
    -(k : ℤ) - 4 ≤ d a (k + 2) ∧ d a (k + 2) ≤ (k : ℤ) + 4 := by
  intro k
  induction k with
  | zero =>
    have r : a 2 = b 1 + 2 * b 0 := s.hrec 0
    have g : b 1 ≤ b 0 + 2 := b_gap_le s 0
    have l : b 0 < b 1 := s.hb (by norm_num)
    have h0 := s.b0
    unfold d
    push_cast
    omega
  | succ k ih =>
    have h := diff s k
    show -((k + 1 : ℕ) : ℤ) - 4 ≤ d a (k + 3) ∧ d a (k + 3) ≤ ((k + 1 : ℕ) : ℤ) + 4
    push_cast
    constructor <;> linarith [h.1, h.2, ih.1, ih.2]

theorem reach (s : Sol a b) : ∀ k : ℕ, ∃ j, 2 ≤ j ∧ d a j = d a 2 + k := by
  intro k
  induction k with
  | zero => exact ⟨2, le_refl _, by simp⟩
  | succ k ih =>
    obtain ⟨j, hj, hd⟩ := ih
    obtain ⟨n, hn, hn1, _⟩ := dR s j hj
    obtain ⟨n', hn', _, hn2⟩ := dR s n hn
    exact ⟨n' + 1, by omega, by rw [hn2, hn1, hd]; push_cast; ring⟩

theorem reach_neg (s : Sol a b) : ∀ k : ℕ, ∃ j, 2 ≤ j ∧ d a j = -1 - (d a 2 + k) := by
  intro k
  obtain ⟨j, hj, hd⟩ := reach s k
  obtain ⟨n, hn, hn1, _⟩ := dR s j hj
  exact ⟨n, hn, by rw [hn1, hd]⟩

/-- A discrete intermediate value statement for sequences that drop by at most 1. -/
theorem ivt (f : ℕ → ℤ) (z : ℤ) (p : ℕ) (hstep : ∀ n, p ≤ n → f n - 1 ≤ f (n + 1))
    (hp : z ≤ f p) : ∀ q, p ≤ q → f q ≤ z → ∃ n, p ≤ n ∧ f n = z := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => intro h; exact ⟨p, le_refl _, le_antisymm h hp⟩
  | succ q hq ih =>
    intro h
    by_cases hc : f q ≤ z
    · exact ih hc
    · grind

theorem main_proof : ∀ a b : ℕ → ℕ, IsSol a b →
    (∀ z : ℤ, Set.Infinite {n : ℕ | d a n = z}) ∧
    (∀ n : ℕ, 2 < n → -2 < d a n - d a (n - 1) ∧ d a n - d a (n - 1) < 2) := by
  intro a b h
  have s := sol_of_isSol h
  constructor
  · intro z
    apply Set.infinite_of_forall_exists_gt
    intro N
    have hz0 := abs_nonneg z
    have hz1 := le_abs_self z
    have hz2 := neg_abs_le z
    obtain ⟨j1, hj1, hd1⟩ := reach s (|z| + N + 7 - d a 2).toNat
    obtain ⟨k1, rfl⟩ : ∃ k1, j1 = k1 + 2 := ⟨j1 - 2, by omega⟩
    have hb1 := bound2 s k1
    have t1 := Int.self_le_toNat (|z| + N + 7 - d a 2)
    have h1 : |z| + N + 7 ≤ d a (k1 + 2) := by rw [hd1]; linarith
    obtain ⟨j2, hj2, hd2⟩ := reach_neg s (|z| + (k1 + 2 : ℕ) + 7 - d a 2).toNat
    obtain ⟨k2, rfl⟩ : ∃ k2, j2 = k2 + 2 := ⟨j2 - 2, by omega⟩
    have hb2 := bound2 s k2
    have t2 := Int.self_le_toNat (|z| + (k1 + 2 : ℕ) + 7 - d a 2)
    have h2 : d a (k2 + 2) ≤ -1 - (|z| + (k1 + 2 : ℕ) + 7) := by rw [hd2]; linarith
    have hlt : k1 + 2 ≤ k2 + 2 := by grind
    obtain ⟨n, hn, hnz⟩ := ivt (d a) z (k1 + 2) (fun n hn => by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have h := (diff s k).1
        show d a (k + 2) - 1 ≤ d a (k + 3)
        linarith) (by linarith) (k2 + 2) hlt (by push_cast at h2; linarith)
    refine ⟨n, hnz, ?_⟩
    have : (N : ℤ) < (k1 : ℤ) + 2 := by linarith [hb1.2]
    omega
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h := diff s k
    have e : k + 3 - 1 = k + 2 := rfl
    rw [e]
    constructor <;> linarith [h.1, h.2]

end OMA.P_oeis_a297964

namespace A297964c2Proof

open OMA.S_oeis_a297964_c2

/-! ## (ii) Existence: the greedy construction.
The state after step n is (a n, a (n+1), b n, {a 0, ..., a (n+1)}); b (n+1) is the least number above
b n that is not among a 0, ..., a (n+1), and a (n+2) = b (n+1) + 2 b n. -/

abbrev St := ℕ × ℕ × ℕ × Finset ℕ

lemma ne (s : St) : {m : ℕ | s.2.2.1 < m ∧ m ∉ s.2.2.2}.Nonempty := by
  have hx : ∀ x ∈ s.2.2.2, x ≤ s.2.2.2.sup id := fun x hx => Finset.le_sup (f := id) hx
  exact ⟨s.2.2.1 + s.2.2.2.sup id + 1, show _ < _ by omega, fun h => by have := hx _ h; omega⟩

noncomputable def nb (s : St) : ℕ := sInf {m : ℕ | s.2.2.1 < m ∧ m ∉ s.2.2.2}

noncomputable def step (s : St) : St :=
  (s.2.1, nb s + 2 * s.2.2.1, nb s, insert (nb s + 2 * s.2.2.1) s.2.2.2)

noncomputable def st : ℕ → St
  | 0 => (1, 2, 3, {1, 2})
  | n + 1 => step (st n)

noncomputable def A (n : ℕ) : ℕ := (st n).1
noncomputable def B (n : ℕ) : ℕ := (st n).2.2.1

lemma A_succ (n : ℕ) : A (n+1) = (st n).2.1 := rfl
lemma B_succ (n : ℕ) : B (n+1) = nb (st n) := rfl
lemma A_rec (n : ℕ) : A (n+2) = B (n+1) + 2 * B n := rfl

lemma nb_spec (n : ℕ) : B n < B (n+1) ∧ B (n+1) ∉ (st n).2.2.2 :=
  Nat.sInf_mem (ne (st n))

lemma nb_min (n m : ℕ) (h1 : B n < m) (h2 : m < B (n+1)) : m ∈ (st n).2.2.2 := by
  by_contra h
  exact Nat.notMem_of_lt_sInf h2 ⟨h1, h⟩

lemma memS (n m : ℕ) : m ∈ (st n).2.2.2 ↔ ∃ i ≤ n + 1, A i = m := by
  induction n generalizing m with
  | zero =>
    simp only [st, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      · left; rfl
      · right; rfl
  | succ n ih =>
    change m ∈ insert (A (n+2)) (st n).2.2.2 ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨n+2, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (n+2) with h | h
      · exact Or.inr ⟨i, by omega, rfl⟩
      · left; rw [show i = n + 2 by omega]

lemma A0 : A 0 = 1 := rfl
lemma A1 : A 1 = 2 := rfl
lemma B0 : B 0 = 3 := rfl

lemma Bmono : StrictMono B := strictMono_nat_of_lt_succ fun n => (nb_spec n).1

lemma B3 (n : ℕ) : 3 ≤ B n := B0 ▸ Bmono.monotone (Nat.zero_le n)

lemma Amono : StrictMono A := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases n with _ | _ | n
  · rw [A0, A1]; omega
  · rw [A1, A_rec]; have := B3 (0 + 1); omega
  · rw [A_rec, A_rec]; have := (nb_spec (n+1)).1; have := (nb_spec n).1; omega

lemma A_pos (n : ℕ) : 1 ≤ A n := A0 ▸ Amono.monotone (Nat.zero_le n)

lemma compl : ∀ m : ℕ, 0 < m → (m ∈ Set.range A ↔ m ∉ Set.range B) := by
  intro m hm
  constructor
  · rintro ⟨i, rfl⟩ ⟨j, hj⟩
    rcases j with _ | k
    · rw [B0] at hj
      rcases i with _ | _ | i
      · rw [A0] at hj; omega
      · rw [A1] at hj; omega
      · have := Amono.monotone (show 2 ≤ i + 2 by omega)
        have h2 : A 2 = B 1 + 2 * B 0 := A_rec 0
        have := B3 1
        rw [B0] at h2
        have hj' : A (i + 2) = 3 := hj.symm
        omega
    · rcases Nat.lt_or_ge i (k+2) with h | h
      · exact (nb_spec k).2 ((memS k _).2 ⟨i, by omega, hj.symm⟩)
      · have := Amono.monotone h
        have := A_rec k
        have := B3 k
        omega
  · intro hnb
    have cover : ∀ n, ∀ m, 0 < m → m < B n → m ∈ Set.range A ∨ m ∈ Set.range B := by
      intro n
      induction n with
      | zero =>
        intro m hm h
        rw [B0] at h
        left
        interval_cases m
        · exact ⟨0, A0⟩
        · exact ⟨1, A1⟩
      | succ n ih =>
        intro m hm h
        rcases Nat.lt_trichotomy m (B n) with h' | h' | h'
        · exact ih m hm h'
        · exact Or.inr ⟨n, h'.symm⟩
        · obtain ⟨i, -, hi⟩ := (memS n m).1 (nb_min n m h' h)
          exact Or.inl ⟨i, hi⟩
    have hB : m < B m := by
      have : ∀ n, n < B n := fun n => by
        induction n with
        | zero => rw [B0]; omega
        | succ n ih => have := (nb_spec n).1; omega
      exact this m
    exact (cover m m hm hB).resolve_right hnb

/-- The complementarity of `IsSol` in the pointwise form used below. -/
lemma compl_of (a b : ℕ → ℕ) (hd : Disjoint (Set.range a) (Set.range b))
    (hu : Set.range a ∪ Set.range b = {m : ℕ | 1 ≤ m}) :
    ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b) := by
  intro m hm
  constructor
  · exact fun h h' => Set.disjoint_left.mp hd h h'
  · intro h
    have : m ∈ Set.range a ∪ Set.range b := by rw [hu]; exact hm
    exact this.resolve_right h

theorem exists_sol : ∃ a b : ℕ → ℕ, IsSol a b := by
  refine ⟨A, B, Amono, Bmono, ?_, ?_, A0, A1, B0, fun n hn => ?_⟩
  · rw [Set.disjoint_left]
    rintro m ⟨i, rfl⟩ hb
    exact (compl (A i) (A_pos i)).1 ⟨i, rfl⟩ hb
  · ext m
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact A_pos i
      · have := B3 j; omega
    · intro hm
      by_cases h : m ∈ Set.range B
      · exact Or.inr h
      · exact Or.inl ((compl m hm).2 h)
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [A_rec, A0, A1]
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    omega

/-! ## (iii) Uniqueness. -/

/-- One half of the induction step: `b (n+1) < b' (n+1)` is impossible once the pairs agree below. -/
theorem no_lt (a b a' b' : ℕ → ℕ) (B : StrictMono b)
    (c : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (A' : StrictMono a') (B' : StrictMono b')
    (c' : ∀ m : ℕ, 0 < m → (m ∈ Set.range a' ↔ m ∉ Set.range b'))
    (hb0 : b 0 = 3)
    (r' : ∀ n : ℕ, 2 ≤ n → a' n = a' 0 * b' (n - 1) + a' 1 * b' (n - 2))
    (ha0' : a' 0 = 1) (ha1' : a' 1 = 2)
    (n : ℕ) (ha : ∀ i ≤ n + 1, a i = a' i) (hb : ∀ i ≤ n, b i = b' i) :
    ¬ b (n+1) < b' (n+1) := by
  intro hlt
  have hpos : 0 < b (n+1) := by have := B (show 0 < n + 1 by omega); omega
  have hna : b (n+1) ∉ Set.range a := fun h => (c _ hpos).1 h ⟨n+1, rfl⟩
  have hnb' : b (n+1) ∉ Set.range b' := by
    rintro ⟨j, hj⟩
    rcases Nat.lt_or_ge j (n+1) with h | h
    · have := hb j (by omega)
      have := B h
      omega
    · have := B'.monotone h
      omega
  obtain ⟨k, hk⟩ := (c' _ hpos).2 hnb'
  rcases Nat.lt_or_ge k (n+2) with h | h
  · exact hna ⟨k, by rw [ha k (by omega), hk]⟩
  · have h1 := A'.monotone h
    have h2 := r' (n+2) (by omega)
    simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, ha0', ha1'] at h2
    omega

theorem uniq : ∀ a b a' b' : ℕ → ℕ, IsSol a b → IsSol a' b' → a = a' ∧ b = b' := by
  intro a b a' b' ⟨A, B, hd, hu, a0, a1, b0, r⟩ ⟨A', B', hd', hu', a0', a1', b0', r'⟩
  have c := compl_of a b hd hu
  have c' := compl_of a' b' hd' hu'
  have key : ∀ n, (∀ i ≤ n + 1, a i = a' i) ∧ (∀ i ≤ n, b i = b' i) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · interval_cases i <;> omega
      · interval_cases i; omega
    | succ n ih =>
      obtain ⟨ha, hb⟩ := ih
      have e1 := no_lt a b a' b' B c A' B' c' b0 r' a0' a1' n ha hb
      have e2 := no_lt a' b' a b B' c' A B c b0' r a0 a1 n (fun i hi => (ha i hi).symm)
        (fun i hi => (hb i hi).symm)
      have hbn : b (n+1) = b' (n+1) := by omega
      have hb' : ∀ i ≤ n + 1, b i = b' i := fun i hi => by
        rcases Nat.lt_or_ge i (n+1) with h | h
        · exact hb i (by omega)
        · rw [show i = n + 1 by omega, hbn]
      refine ⟨fun i hi => ?_, hb'⟩
      rcases Nat.lt_or_ge i (n+2) with h | h
      · exact ha i (by omega)
      · have h2 := r (n+2) (by omega)
        have h2' := r' (n+2) (by omega)
        simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h2 h2'
        rw [show i = n + 2 by omega, h2, h2', a0, a1, a0', a1', hbn, hb n le_rfl]
  exact ⟨funext fun n => (key n).1 n (by omega), funext fun n => (key n).2 n le_rfl⟩

end A297964c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a297964_c2.main :=
  ⟨OMA.P_oeis_a297964.main_proof, A297964c2Proof.exists_sol, A297964c2Proof.uniq⟩
