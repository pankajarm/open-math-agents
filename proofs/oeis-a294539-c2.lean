import OMAStatements.S_oeis_a294539_c2
import Mathlib

-- Conjunct (i): the merged parent proof of oeis-a294539 (credited on the site to @rexmhall09, PR #26844;
-- statement by @schulzee), copied unchanged apart from its name and written-out statement.
-- Conjuncts (ii) existence and (iii) uniqueness are this edition's own; they use no lemma of the
-- parent proof. Their skeleton is adapted from the accepted oeis-a294536-c2 and oeis-a294556-c2
-- editions (here with the term n added to the equation of A294536).

namespace A294539c2Proof

section Parent
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bbac3a7d4614e6592a32e3042190ad9d2f293ae4/proofs/oeis-a294539.lean#L5-L26 (via LTS Wiki)
-- Clark Kimberling's conjecture, formalized by @schulzee.
-- The linked proof bounds the complementary gaps and the golden-ratio
-- error. Use the actual recurrence in both arguments, so the error
-- induction needs no separate uniform upper bound for the correction.
open goldenRatio Real Filter

theorem parent_main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
    (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
    a 0 = 1 → a 1 = 2 → b 0 = 3 →
    (∀ n : ℕ, 2 ≤ n → a n + 1 = a (n - 1) + a (n - 2) + b (n - 2) + n) →
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
      (nhds ((1 + Real.sqrt 5) / 2)) := by
  intro a b A B c _ _ _ r
  have P n := r (n + 2) (by lia)
  simp at P
  have Q n : ¬b n + 2 < b (n+1) := by
    intro
    have Y d := (c (b n + 1 + d % 2) (by lia)).2 fun ⟨j, _⟩ => by
      have := @B j n
      have := @B (n+1) j
      lia +mbtc
    obtain ⟨⟨i, _⟩, ⟨j, _⟩⟩ := Y 0, Y 1
    have : _ ∧ _ ∧ _ ∧ _ := ⟨@B 0 n, @A j i, @A (i+1) j, r (i+1)⟩
    lia +mbtc (splits := 18)
  have p := one_lt_goldenRatio
  apply tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm ?_ (by
    simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 2 p).comp
      (tendsto_add_atTop_nat 2)).const_mul (4 * φ^2)))
  intro n
  have H n : 0 < φ ^ n ∧ φ ^ n ≤ a n ∧ |a (n+1) - a n * φ| ≤ 4 * (n+2)^2 ∧
      φ < 2 ∧ φ ^ n * φ ≤ a (n+1) ∧ b n ≤ 2 * n + 3 := by
    induction' n with n <;> rify [abs_le, pow_succ] at * <;> split_ands <;>
      nlinarith [P n, Q n, goldenRatio_sq, show (0 : ℝ) ≤ b n by positivity]
  have ⟨q, g, t, _⟩ := H n
  rw [div_sub' (q.trans_le g).ne', norm_div, Real.norm_natCast]
  exact (div_le_div₀ (by positivity) t q g).trans_eq (by rw [pow_add]; field_simp)

end Parent

/-! ## (ii) Existence: the greedy construction.
The state after step n is (a n, a (n+1), b n, {a 0, ..., a (n+1)}); a (n+2) is given by the
equation from a (n+1), a n, b n, and b (n+1) is the least number above b n that is not among
a 0, ..., a (n+2). -/

abbrev St := ℕ × ℕ × ℕ × Finset ℕ

lemma ne (b : ℕ) (S : Finset ℕ) : {m : ℕ | b < m ∧ m ∉ S}.Nonempty :=
  by
    have hx : ∀ x ∈ S, x ≤ S.sup id := fun x hx => Finset.le_sup (f := id) hx
    exact ⟨b + S.sup id + 1, show _ < _ by omega, fun h => by have := hx _ h; omega⟩

noncomputable def nb (b : ℕ) (S : Finset ℕ) : ℕ := sInf {m : ℕ | b < m ∧ m ∉ S}

noncomputable def step (n : ℕ) (s : St) : St :=
  (s.2.1, s.2.1 + s.1 + s.2.2.1 + (n + 1), nb s.2.2.1 (insert (s.2.1 + s.1 + s.2.2.1 + (n + 1)) s.2.2.2),
    insert (s.2.1 + s.1 + s.2.2.1 + (n + 1)) s.2.2.2)

noncomputable def st : ℕ → St
  | 0 => (1, 2, 3, {1, 2})
  | n + 1 => step n (st n)

noncomputable def A (n : ℕ) : ℕ := (st n).1
noncomputable def B (n : ℕ) : ℕ := (st n).2.2.1

lemma A_succ (n : ℕ) : A (n+1) = (st n).2.1 := rfl
lemma B_succ (n : ℕ) : B (n+1) = nb (B n) (st (n+1)).2.2.2 := rfl
lemma A_rec (n : ℕ) : A (n+2) = A (n+1) + A n + B n + (n + 1) := rfl

lemma nb_spec (n : ℕ) : B n < B (n+1) ∧ B (n+1) ∉ (st (n+1)).2.2.2 :=
  Nat.sInf_mem (ne _ _)

lemma nb_min (n m : ℕ) (h1 : B n < m) (h2 : m < B (n+1)) : m ∈ (st (n+1)).2.2.2 := by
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
  rcases n with _ | n
  · rw [A0, A1]; omega
  · rw [A_rec]; have := B3 n; omega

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
        have h2 : A 2 = A 1 + A 0 + B 0 + (0 + 1) := A_rec 0
        rw [A0, A1, B0] at h2
        have hj' : A (i + 2) = 3 := hj.symm
        have := B3 1
        omega
    · rcases Nat.lt_or_ge i (k+3) with h | h
      · exact (nb_spec k).2 ((memS (k+1) _).2 ⟨i, by omega, hj.symm⟩)
      · have := Amono.monotone h
        have : A (k+3) = A (k+2) + A (k+1) + B (k+1) + (k + 1 + 1) := A_rec (k+1)
        have := B3 (k+1)
        have := A0 ▸ Amono.monotone (Nat.zero_le (k+1))
        have := A0 ▸ Amono.monotone (Nat.zero_le (k+2))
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
        · obtain ⟨i, -, hi⟩ := (memS (n+1) m).1 (nb_min n m h' h)
          exact Or.inl ⟨i, hi⟩
    have hB : m < B m := by
      have : ∀ n, n < B n := fun n => by
        induction n with
        | zero => rw [B0]; omega
        | succ n ih => have := (nb_spec n).1; omega
      exact this m
    exact (cover m m hm hB).resolve_right hnb


/-! ## (iii) Uniqueness. -/

/-- One half of the induction step: `b (n+1) < b' (n+1)` is impossible once the pairs agree below. -/
theorem no_lt (a b a' b' : ℕ → ℕ) (B : StrictMono b)
    (c : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (A' : StrictMono a') (B' : StrictMono b')
    (c' : ∀ m : ℕ, 0 < m → (m ∈ Set.range a' ↔ m ∉ Set.range b'))
    (hb0 : b 0 = 3)
    (r' : ∀ n : ℕ, 2 ≤ n → a' n + 1 = a' (n - 1) + a' (n - 2) + b' (n - 2) + n)
    (n : ℕ) (ha : ∀ i ≤ n + 2, a i = a' i) (hb : ∀ i ≤ n, b i = b' i) :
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
  rcases Nat.lt_or_ge k (n+3) with h | h
  · exact hna ⟨k, by rw [ha k (by omega), hk]⟩
  · have h1 := A'.monotone h
    have h2 := r' (n+3) (by omega)
    simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at h2
    have h3 := A' (show n + 1 < n + 2 by omega)
    omega

theorem uniq : ∀ a b a' b' : ℕ → ℕ, StrictMono a → StrictMono b →
      (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
      a 0 = 1 → a 1 = 2 → b 0 = 3 →
      (∀ n : ℕ, 2 ≤ n → a n + 1 = a (n - 1) + a (n - 2) + b (n - 2) + n) →
      StrictMono a' → StrictMono b' →
      (∀ m : ℕ, 0 < m → (m ∈ Set.range a' ↔ m ∉ Set.range b')) →
      a' 0 = 1 → a' 1 = 2 → b' 0 = 3 →
      (∀ n : ℕ, 2 ≤ n → a' n + 1 = a' (n - 1) + a' (n - 2) + b' (n - 2) + n) →
      a = a' ∧ b = b' := by
  intro a b a' b' A B c a0 a1 b0 r A' B' c' a0' a1' b0' r'
  have key : ∀ n, (∀ i ≤ n + 2, a i = a' i) ∧ (∀ i ≤ n, b i = b' i) := by
    intro n
    induction n with
    | zero =>
      have h2 := r 2 (by omega)
      have h2' := r' 2 (by omega)
      simp only [show 2 - 1 = 1 by omega, show 2 - 2 = 0 by omega] at h2 h2'
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · interval_cases i <;> omega
      · interval_cases i; omega
    | succ n ih =>
      obtain ⟨ha, hb⟩ := ih
      have e1 := no_lt a b a' b' B c A' B' c' b0 r' n ha hb
      have e2 := no_lt a' b' a b B' c' A B c b0' r n (fun i hi => (ha i hi).symm)
        (fun i hi => (hb i hi).symm)
      have hbn : b (n+1) = b' (n+1) := by omega
      have hb' : ∀ i ≤ n + 1, b i = b' i := fun i hi => by
        rcases Nat.lt_or_ge i (n+1) with h | h
        · exact hb i (by omega)
        · rw [show i = n + 1 by omega, hbn]
      refine ⟨fun i hi => ?_, hb'⟩
      rcases Nat.lt_or_ge i (n+3) with h | h
      · exact ha i (by omega)
      · have h2 := r (n+3) (by omega)
        have h2' := r' (n+3) (by omega)
        simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at h2 h2'
        rw [show i = n + 3 by omega]
        have := ha (n+2) le_rfl; have := ha (n+1) (by omega)
        omega
  exact ⟨funext fun n => (key n).1 n (by omega), funext fun n => (key n).2 n le_rfl⟩


theorem exists_pair : ∃ a b : ℕ → ℕ, StrictMono a ∧ StrictMono b ∧
      (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) ∧
      a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 3 ∧
      (∀ n : ℕ, 2 ≤ n → a n + 1 = a (n - 1) + a (n - 2) + b (n - 2) + n) := by
  refine ⟨A, B, Amono, Bmono, compl, A0, A1, B0, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [A_rec]
  have := B3 k
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
  omega

end A294539c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a294539_c2.main :=
  ⟨A294539c2Proof.parent_main, A294539c2Proof.exists_pair, A294539c2Proof.uniq⟩
