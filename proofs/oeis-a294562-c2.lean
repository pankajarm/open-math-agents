import OMAStatements.S_oeis_a294562_c2
import Mathlib

/-!
Proof of the A294562 edition.
(i) is the merged parent proof (credited on the site to @rexmhall09, PR #27514 of
lefttosolve2/open-math-agents, the latest credit record), its tactic body copied unchanged inside
the namespace `A294562c2Proof`, with its final theorem stated as `parent_main`.
(ii) and (iii) are proved in `A294562c2Claim` (the greedy construction and the uniqueness induction
of the oeis-a294563-c2 edition, with the equation solved for a(n+2) replaced by this entry's).
-/

namespace A294562c2Proof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e775e04ec5a193eb51dfaf4bae59673893c1989/proofs/oeis-a294562.lean#L5-L26 (via LTS Wiki)
-- Clark Kimberling's conjecture, formalized by @schulzee.
-- Retain the linked proof's gap argument and golden-ratio estimate.
-- Use the gap b(n+1)-b(n) and the exact recurrence to
-- absorb the correction directly in the error induction.
open goldenRatio Real Filter

theorem parent_main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
      (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
      a 0 = 1 → a 1 = 2 → b 0 = 3 →
      (∀ n : ℕ, 2 ≤ n → a n + b (n - 2) = a (n - 1) + a (n - 2) + b (n - 1) + 1) →
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
        (nhds ((1 + Real.sqrt 5) / 2)) := by
  intro a b A B c _ _ _ r
  have P n := r (n + 2) (by lia)
  simp at P
  have D n := B (lt_add_one n)
  have Q n : ¬b n + 2 < b (n+1) := by
    intro
    have Y d := (c (b n + 1 + d % 2) (by lia)).2 fun ⟨j, _⟩ => by
      have := @B j n
      have := @B (n+1) j
      lia +mbtc
    obtain ⟨⟨i, _⟩, ⟨j, _⟩⟩ := Y 0, Y 1
    have : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨@B 0 n, @A j i, @A (i+1) j, D (i-1), r (i+1)⟩
    lia +mbtc (splits := 18)
  have p := one_lt_goldenRatio
  apply tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm ?_ (by
    simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 2 p).comp
      (tendsto_add_atTop_nat 2)).const_mul (4 * φ * φ)))
  intro n
  have H n : 0 < φ ^ n ∧ φ ^ n ≤ a n ∧ |a (n+1) - a n * φ| ≤ 4 * (n+2)^2 ∧
      φ < 2 ∧ φ ^ n * φ ≤ a (n+1) ∧ b n ≤ 2 * n + 3 := by
    induction' n with n <;> rify [abs_le, pow_succ] at * <;> split_ands <;>
      nlinarith [P n, Q n, D n, goldenRatio_sq]
  have ⟨q, g, t, _⟩ := H n
  rw [div_sub' (q.trans_le g).ne', norm_div]
  simp
  exact (div_le_div₀ (by positivity) t q g).trans_eq (by rw [pow_add]; field_simp)

end A294562c2Proof

namespace A294562c2Claim

open OMA.S_oeis_a294562_c2

/-! ## (ii) Existence: the greedy construction.
The state after step n is (a n, a (n+1), b n, {a 0, ..., a (n+1)}); b (n+1) is the least number above
b n that is not among a 0, ..., a (n+1), and a (n+2) is given by the equation, solved for a (n+2). -/

/-- a (n+2) from a (n+1) = x, a n = y, b (n+1) = u, b n = v (the equation solved for a (n+2)). -/
def F (n x y u v : ℕ) : ℕ := x + y + u + 1 - v

abbrev St := ℕ × ℕ × ℕ × Finset ℕ

lemma ne (s : St) : {m : ℕ | s.2.2.1 < m ∧ m ∉ s.2.2.2}.Nonempty := by
  have hx : ∀ x ∈ s.2.2.2, x ≤ s.2.2.2.sup id := fun x hx => Finset.le_sup (f := id) hx
  exact ⟨s.2.2.1 + s.2.2.2.sup id + 1, show _ < _ by omega, fun h => by have := hx _ h; omega⟩

noncomputable def nb (s : St) : ℕ := sInf {m : ℕ | s.2.2.1 < m ∧ m ∉ s.2.2.2}

noncomputable def step (n : ℕ) (s : St) : St :=
  (s.2.1, F n s.2.1 s.1 (nb s) s.2.2.1, nb s, insert (F n s.2.1 s.1 (nb s) s.2.2.1) s.2.2.2)

noncomputable def st : ℕ → St
  | 0 => (1, 2, 3, {1, 2})
  | n + 1 => step n (st n)

noncomputable def A (n : ℕ) : ℕ := (st n).1
noncomputable def B (n : ℕ) : ℕ := (st n).2.2.1

lemma A_succ (n : ℕ) : A (n+1) = (st n).2.1 := rfl
lemma B_succ (n : ℕ) : B (n+1) = nb (st n) := rfl
lemma A_rec (n : ℕ) : A (n+2) = F n (A (n+1)) (A n) (B (n+1)) (B n) := rfl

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

lemma Bge (n : ℕ) : n + 3 ≤ B n := by
  have := Bmono.add_le_nat n 0
  rw [Nat.add_zero, B0] at this
  exact this

lemma A_step (n : ℕ) : A (n+1) < A (n+2) := by
  rw [A_rec, F]; have := Bmono (show n < n + 1 by omega); omega

lemma Ble (k : ℕ) : B k ≤ A (k+1) + 1 := by
  induction k with
  | zero => rw [B0, A1]
  | succ k ih =>
    show B (k+1) ≤ A (k+2) + 1
    rw [A_rec, F]; omega

lemma A_pos (k : ℕ) : 1 ≤ A k := by
  rcases k with _ | _ | k
  · rw [A0]
  · rw [A1]; omega
  · rw [A_rec, F]; have := Bmono (show k < k + 1 by omega); omega

lemma A_gt_B (k : ℕ) : B (k+1) < A (k+2) := by
  have := Ble k
  have := A_pos k
  have := Bmono (show k < k + 1 by omega)
  rw [A_rec, F]; omega

lemma A_eqn (k : ℕ) : A (k + 2) + B k = A (k + 1) + A k + B (k + 1) + 1 := by
  rw [A_rec, F]; have := Bmono (show k < k + 1 by omega); omega

theorem sol_rec (a b : ℕ → ℕ) (h : IsSolution a b) (n : ℕ) :
    a (n+2) = F n (a (n+1)) (a n) (b (n+1)) (b n) := by
  have e := h.2.2.2.2.2.2 (n+2) (by omega)
  simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at e
  rw [F]; omega

/-- For any solution, b k ≤ a (k+1) + 1: at k = 0 this is 3 ≤ 3, and the equation carries it on. -/
theorem sol_le (a b : ℕ → ℕ) (h : IsSolution a b) (k : ℕ) : b k ≤ a (k+1) + 1 := by
  induction k with
  | zero => rw [h.2.2.2.2.2.1, h.2.2.2.2.1]
  | succ k ih =>
    have e := h.2.2.2.2.2.2 (k+2) (by omega)
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at e
    show b (k+1) ≤ a (k+2) + 1
    omega

theorem sol_gt (a b : ℕ → ℕ) (h : IsSolution a b) (k : ℕ) : b (k+1) < a (k+2) := by
  have e := h.2.2.2.2.2.2 (k+2) (by omega)
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at e
  have := sol_le a b h k
  have := h.1.monotone (Nat.zero_le k)
  have := h.2.2.2.1
  omega

lemma Amono : StrictMono A := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rcases n with _ | n
  · rw [A0, A1]; omega
  · exact A_step n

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
        have : B 1 < A 2 := A_gt_B 0
        have : 1 + 3 ≤ B 1 := Bge 1
        have hj' : A (i + 2) = 3 := hj.symm
        omega
    · rcases Nat.lt_or_ge i (k+2) with h | h
      · exact (nb_spec k).2 ((memS k _).2 ⟨i, by omega, hj.symm⟩)
      · have := Amono.monotone h
        have := A_gt_B k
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
    have hB : m < B m := by have := Bge m; omega
    exact (cover m m hm hB).resolve_right hnb

theorem exists_sol : IsSolution A B := by
  refine ⟨Amono, Bmono, compl, A0, A1, B0, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  exact A_eqn k

/-! ## (iii) Uniqueness. -/

/-- One half of the induction step: `b (n+1) < b' (n+1)` is impossible once the pairs agree below. -/
theorem no_lt (a b a' b' : ℕ → ℕ) (B : StrictMono b)
    (c : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (A' : StrictMono a') (B' : StrictMono b')
    (c' : ∀ m : ℕ, 0 < m → (m ∈ Set.range a' ↔ m ∉ Set.range b'))
    (n : ℕ) (hgt : b' (n+1) < a' (n+2)) (ha : ∀ i ≤ n + 1, a i = a' i) (hb : ∀ i ≤ n, b i = b' i) :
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
    omega

theorem unique (a b a' b' : ℕ → ℕ) (h : IsSolution a b) (h' : IsSolution a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨hA, hB, c, a0, a1, b0, r⟩ := h
  obtain ⟨hA', hB', c', a0', a1', b0', r'⟩ := h'
  have key : ∀ n, (∀ i ≤ n + 1, a i = a' i) ∧ (∀ i ≤ n, b i = b' i) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · interval_cases i <;> omega
      · interval_cases i; omega
    | succ n ih =>
      obtain ⟨ha, hb⟩ := ih
      have e1 := no_lt a b a' b' hB c hA' hB' c' n
        (sol_gt a' b' ⟨hA', hB', c', a0', a1', b0', r'⟩ n) ha hb
      have e2 := no_lt a' b' a b hB' c' hA hB c n
        (sol_gt a b ⟨hA, hB, c, a0, a1, b0, r⟩ n) (fun i hi => (ha i hi).symm)
        (fun i hi => (hb i hi).symm)
      have hbn : b (n+1) = b' (n+1) := by omega
      have hb' : ∀ i ≤ n + 1, b i = b' i := fun i hi => by
        rcases Nat.lt_or_ge i (n+1) with h | h
        · exact hb i (by omega)
        · rw [show i = n + 1 by omega, hbn]
      refine ⟨fun i hi => ?_, hb'⟩
      rcases Nat.lt_or_ge i (n+2) with h | h
      · exact ha i (by omega)
      · rw [show i = n + 2 by omega, sol_rec a b ⟨hA, hB, c, a0, a1, b0, r⟩ n,
          sol_rec a' b' ⟨hA', hB', c', a0', a1', b0', r'⟩ n, ha (n+1) le_rfl, ha n (by omega), hbn,
          hb n le_rfl]
  exact ⟨funext fun n => (key n).1 n (by omega), funext fun n => (key n).2 n le_rfl⟩

end A294562c2Claim

theorem OMA.solution : type_of% @OMA.S_oeis_a294562_c2.main :=
  ⟨A294562c2Proof.parent_main, ⟨_, _, A294562c2Claim.exists_sol⟩, A294562c2Claim.unique⟩
