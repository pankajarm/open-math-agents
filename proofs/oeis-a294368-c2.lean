import OMAStatements.S_oeis_a294368_c2
import Mathlib

-- Problem: OEIS A294368, Kimberling's comment that the complementary sequences a() and b() are
-- uniquely determined by the titular equation and initial values (existence and uniqueness),
-- together with the parent's golden-ratio limit.
-- Statement: statements/oeis-a294368-c2.lean (declaration OMA.S_oeis_a294368_c2.main)
-- Credit: conjunct (i) is the merged parent proof by @schulzee (PR #26184, the latest credit
-- record), its tactic body copied unchanged. Conjuncts (ii)-(iii) are new in this edition.
--
-- Proof of (ii)-(iii). Let T a b n be the set of positive x different from a(0..n) and b(0..n-1).
-- For a solution, a(n+1) > b(n) (from the equation, and 3 > 2 at n = 0), and then
-- b(n) = min T a b n: numbers below b(n) are terms of a with index <= n or of b with index < n.
-- So a solution is determined step by step (uniqueness). Conversely sa, sb defined by the
-- equation and b(n) = min T sa sb n are complementary (existence).

namespace A294368c2Proof

section parent
open goldenRatio Real Filter

theorem parent_main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
      (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
      a 0 = 1 → a 1 = 3 → b 0 = 2 → b 1 = 4 →
      (∀ n : ℕ, 2 ≤ n → a n = a (n - 1) + a (n - 2) + b (n - 1) + n + 1) →
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
        (nhds ((1 + Real.sqrt 5) / 2)) := by
  intro a b A B c _ _ _ _ r
  have P n : a (n+1) + a n ≤ a (n+2) ∧ a (n+2) ≤ a (n+1) + a n + 4 * b (n+1) := by
    have : _ ∧ _ ∧ _ := ⟨r (n+2), @B n (n+1), B.add_le_nat n 0⟩
    lia
  have Q n : ¬b n + 2 < b (n+1) := by
    intro
    have Y d := (c (b n + 1 + d % 2) (by lia)).2 fun ⟨j, _⟩ => by
      have := @B j n
      have := @B (n+1) j
      lia +mbtc
    obtain ⟨⟨i, _⟩, ⟨j, _⟩⟩ := Y 0, Y 1
    have : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨@B 0 n, @A j i, @A (i+1) j, @A 0 (i-1), P (i-1)⟩
    lia +mbtc
  have p := one_lt_goldenRatio
  apply tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (tendsto_pow_const_div_const_pow_of_one_lt 2 p))
  refine eventually_atTop.2 ⟨34,fun n h => ?_⟩
  have H n : 0 < φ ^ n ∧ φ ^ n ≤ a n ∧ |a (n+1) - a n * φ| ≤ 32 * (n+1) ∧ 3*φ < 5 ∧ φ ^ n * φ ≤ a (n+1) ∧ b n ≤ 2 * n + 3 := by
    induction' n with n <;> rify [abs_le, pow_succ] at * <;> split_ands <;> nlinarith [P n, Q n, goldenRatio_sq]
  have ⟨q, g, t, _⟩ := H n
  rw [div_sub' (q.trans_le g).ne', norm_div, Real.norm_natCast]
  gcongr
  apply t.trans
  rify at h
  nlinarith

end parent

open OMA.S_oeis_a294368_c2

/-- The positive integers different from a(0), ..., a(n) and from b(0), ..., b(n-1). -/
def T (a b : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {x | 0 < x ∧ (∀ i ≤ n, a i ≠ x) ∧ (∀ j < n, b j ≠ x)}

theorem T_ne (a b : ℕ → ℕ) (n : ℕ) : (T a b n).Nonempty := by
  refine ⟨(Finset.range (n + 1)).sup a + (Finset.range n).sup b + 1, by omega, ?_, ?_⟩
  · intro i hi
    have := Finset.le_sup (f := a) (Finset.mem_range.2 (show i < n + 1 by omega))
    omega
  · intro j hj
    have := Finset.le_sup (f := b) (Finset.mem_range.2 hj)
    omega

mutual
noncomputable def sa : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => sa (n + 1) + sa n + sb (n + 1) + (n + 3)
  termination_by n => 2 * n
noncomputable def sb (n : ℕ) : ℕ :=
  sInf {x | 0 < x ∧ (∀ i : Fin (n + 1), sa i.val ≠ x) ∧ (∀ j : Fin n, sb j.val ≠ x)}
  termination_by 2 * n + 1
  decreasing_by
    all_goals first
      | (have := (‹Fin (n + 1)›).isLt; omega)
      | (have := (‹Fin n›).isLt; omega)
end

theorem sb_eq (n : ℕ) : sb n = sInf (T sa sb n) := by
  rw [sb]
  congr 1
  ext x
  simp only [T, Set.mem_ofPred_eq, Fin.forall_iff, Nat.lt_succ_iff]

theorem sb_mem (n : ℕ) : sb n ∈ T sa sb n := by
  rw [sb_eq]; exact Nat.sInf_mem (T_ne _ _ n)

theorem sb_min (n y : ℕ) (hy0 : 0 < y) (hy : y < sb n) :
    (∃ i ≤ n, sa i = y) ∨ (∃ j < n, sb j = y) := by
  by_contra h
  push Not at h
  have := Nat.sInf_le (show y ∈ T sa sb n from ⟨hy0, h.1, h.2⟩)
  rw [← sb_eq] at this
  omega

theorem sa0 : sa 0 = 1 := by rw [sa]
theorem sa1 : sa 1 = 3 := by rw [sa]
theorem sa2 (n : ℕ) : sa (n + 2) = sa (n + 1) + sa n + sb (n + 1) + (n + 3) := by rw [sa]

theorem sb_pos (n : ℕ) : 0 < sb n := (sb_mem n).1

theorem sa_mono : StrictMono sa := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | k
  · rw [sa0, sa1]; omega
  · rw [sa2]; have := sb_pos (k + 1); omega

theorem sb0 : sb 0 = 2 := by
  have hm := sb_mem 0
  have h1 : sb 0 ≠ 1 := fun h => hm.2.1 0 le_rfl (by rw [sa0, h])
  have h2 : sb 0 ≤ 2 := by
    rw [sb_eq]
    refine Nat.sInf_le ⟨by omega, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [sa0]; omega
  have := hm.1
  omega

theorem sb_lt_sa (n : ℕ) : sb n < sa (n + 1) := by
  rcases n with _ | k
  · rw [sb0, sa1]; omega
  · rw [sa2]; omega

theorem sb_mono : StrictMono sb := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_contra hc
  have hm := sb_mem (n + 1)
  have hne : sb n ≠ sb (n + 1) := hm.2.2 n (by omega)
  rcases sb_min n (sb (n + 1)) hm.1 (by omega) with ⟨i, hi, h⟩ | ⟨j, hj, h⟩
  · exact hm.2.1 i (by omega) h
  · exact hm.2.2 j (by omega) h

theorem sb1 : sb 1 = 4 := by
  have hm := sb_mem 1
  have hgt : 2 < sb 1 := sb0 ▸ sb_mono (show 0 < 1 by omega)
  have h3 : sb 1 ≠ 3 := fun h => hm.2.1 1 le_rfl (by rw [sa1, h])
  have h4 : sb 1 ≤ 4 := by
    rw [sb_eq]
    refine Nat.sInf_le ⟨by omega, ?_, ?_⟩
    · intro i hi
      interval_cases i
      · rw [sa0]; omega
      · rw [sa1]; omega
    · intro j hj
      obtain rfl : j = 0 := by omega
      rw [sb0]; omega
  omega

theorem exists_sol : IsSol sa sb := by
  refine ⟨sa_mono, sb_mono, ?_, sa0, sa1, sb0, sb1, ?_⟩
  · intro m hm
    constructor
    · rintro ⟨i, rfl⟩ ⟨j, hj⟩
      rcases le_or_gt i j with hij | hij
      · exact (sb_mem j).2.1 i hij hj.symm
      · have h1 := sa_mono.monotone (show j + 1 ≤ i by omega)
        have := sb_lt_sa j
        omega
    · intro hb
      have hle : m + 1 ≤ sb (m + 1) := sb_mono.id_le (m + 1)
      rcases sb_min (m + 1) m hm (by omega) with ⟨i, _, h⟩ | ⟨j, _, h⟩
      · exact ⟨i, h⟩
      · exact absurd ⟨j, h⟩ hb
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [sa2]
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
    omega

theorem sol_eq (a b : ℕ → ℕ) (h : IsSol a b) (n : ℕ) : b n = sInf (T a b n) := by
  obtain ⟨ha, hb, hc, h0, h1, h2, h3, hr⟩ := h
  have hlt : b n < a (n + 1) := by
    rcases n with _ | k
    · rw [h2, h1]; omega
    · have := hr (k + 2) (by omega)
      simp only [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel] at this
      show b (k + 1) < a (k + 2)
      omega
  have hpos : 0 < b n := by
    have := hb.monotone (Nat.zero_le n); omega
  have hL : IsLeast (T a b n) (b n) := by
    refine ⟨⟨hpos, ?_, ?_⟩, ?_⟩
    · intro i _ hi
      exact (hc (b n) hpos).1 ⟨i, hi⟩ ⟨n, rfl⟩
    · intro j hj e
      exact (hb hj).ne e
    · rintro x ⟨hx0, hxa, hxb⟩
      by_contra hlt'
      push Not at hlt'
      by_cases hx : x ∈ Set.range b
      · obtain ⟨j, rfl⟩ := hx
        exact hxb j (hb.lt_iff_lt.1 hlt') rfl
      · obtain ⟨i, rfl⟩ := (hc x hx0).2 hx
        rcases le_or_gt i n with hi | hi
        · exact hxa i hi rfl
        · have := ha.monotone (show n + 1 ≤ i by omega)
          omega
  exact hL.csInf_eq.symm

theorem T_congr (a b a' b' : ℕ → ℕ) (n : ℕ) (h1 : ∀ i ≤ n, a i = a' i)
    (h2 : ∀ j < n, b j = b' j) : T a b n = T a' b' n := by
  ext x
  simp only [T, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, q, r⟩
    exact ⟨p, fun i hi => by rw [← h1 i hi]; exact q i hi,
      fun j hj => by rw [← h2 j hj]; exact r j hj⟩
  · rintro ⟨p, q, r⟩
    exact ⟨p, fun i hi => by rw [h1 i hi]; exact q i hi,
      fun j hj => by rw [h2 j hj]; exact r j hj⟩

theorem unique (a b a' b' : ℕ → ℕ) (h : IsSol a b) (h' : IsSol a' b') : a = a' ∧ b = b' := by
  have key : ∀ n, ∀ i ≤ n, a i = a' i ∧ b i = b' i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨h.2.2.2.1.trans h'.2.2.2.1.symm, h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm⟩
    | succ n ih =>
      have ha : a (n + 1) = a' (n + 1) := by
        rcases n with _ | k
        · exact h.2.2.2.2.1.trans h'.2.2.2.2.1.symm
        · have e := h.2.2.2.2.2.2.2 (k + 2) (by omega)
          have e' := h'.2.2.2.2.2.2.2 (k + 2) (by omega)
          simp only [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel] at e e'
          rw [e, e', (ih (k + 1) le_rfl).1, (ih k (by omega)).1, (ih (k + 1) le_rfl).2]
      intro i hi
      rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
      · exact ih i (by omega)
      · obtain rfl : i = n + 1 := by omega
        refine ⟨ha, ?_⟩
        rw [sol_eq a b h, sol_eq a' b' h', T_congr a b a' b' (n + 1)]
        · intro i hi
          rcases Nat.lt_or_ge i (n + 1) with hi2 | hi2
          · exact (ih i (by omega)).1
          · obtain rfl : i = n + 1 := by omega
            exact ha
        · intro j hj
          exact (ih j (by omega)).2
  exact ⟨funext fun i => (key i i le_rfl).1, funext fun i => (key i i le_rfl).2⟩

end A294368c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a294368_c2.main :=
  ⟨A294368c2Proof.parent_main, ⟨_, _, A294368c2Proof.exists_sol⟩, A294368c2Proof.unique⟩
