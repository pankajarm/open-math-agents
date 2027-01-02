import OMAStatements.S_oeis_a294538_c2
import Mathlib

/-!
Proof of the A294538 edition.
(i) is the merged parent proof (credited on the site to @rexmhall09, PR #26842 of
lefttosolve2/open-math-agents, the latest credit record), its tactic body copied unchanged inside
the namespace `A294538c2Proof`, with its final theorem stated as `parent_main`.
(ii) and (iii) are this edition's own and are proved in `A294538c2Claim`.
-/

namespace A294538c2Proof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e86834ccd2c296cb33c08ecbf73ec74f654b0470/proofs/oeis-a294538.lean#L5-L26 (via LTS Wiki)
-- Clark Kimberling's conjecture, formalized by @schulzee.
-- The linked proof bounds the complementary gaps and the golden-ratio
-- error. Use the actual recurrence in both arguments, so the error
-- induction needs no separate uniform upper bound for the correction.
open goldenRatio Real Filter

theorem parent_main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
      (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
      a 0 = 1 → a 1 = 2 → b 0 = 3 →
      (∀ n : ℕ, 2 ≤ n → a n = a (n - 1) + a (n - 2) + b (n - 2) + 2 * n) →
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
        (nhds ((1 + Real.sqrt 5) / 2)) := by
  intro a b A B c _ _ _ r
  have P n := r (n + 2) (by omega)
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

end A294538c2Proof

namespace A294538c2Claim

open OMA.S_oeis_a294538_c2

/-- The positive integers different from a(0), ..., a(n+1) and from b(0), ..., b(n-1). -/
def T (a b : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {x | 0 < x ∧ (∀ i ≤ n + 1, a i ≠ x) ∧ (∀ j < n, b j ≠ x)}

theorem T_ne (a b : ℕ → ℕ) (n : ℕ) : (T a b n).Nonempty := by
  refine ⟨(Finset.range (n + 2)).sup a + (Finset.range n).sup b + 1, by omega, ?_, ?_⟩
  · intro i hi
    have := Finset.le_sup (f := a) (Finset.mem_range.2 (show i < n + 2 by omega))
    omega
  · intro j hj
    have := Finset.le_sup (f := b) (Finset.mem_range.2 hj)
    omega

mutual
noncomputable def sa : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => sa (n + 1) + sa n + sb n + 2 * (n + 2)
  termination_by n => 2 * n
noncomputable def sb (n : ℕ) : ℕ :=
  sInf {x | 0 < x ∧ (∀ i : Fin (n + 2), sa i.val ≠ x) ∧ (∀ j : Fin n, sb j.val ≠ x)}
  termination_by 2 * n + 3
  decreasing_by
    all_goals first
      | (have := (‹Fin (n + 2)›).isLt; omega)
      | (have := (‹Fin n›).isLt; omega)
end

theorem sb_eq (n : ℕ) : sb n = sInf (T sa sb n) := by
  rw [sb]
  congr 1
  ext x
  simp only [T, Set.mem_ofPred_eq, Fin.forall_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun i hi => h1 i (by omega), h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun i hi => h1 i (by omega), h2⟩

theorem sb_mem (n : ℕ) : sb n ∈ T sa sb n := by
  rw [sb_eq]; exact Nat.sInf_mem (T_ne _ _ n)

theorem sb_min (n y : ℕ) (hy0 : 0 < y) (hy : y < sb n) :
    (∃ i ≤ n + 1, sa i = y) ∨ (∃ j < n, sb j = y) := by
  by_contra h
  push Not at h
  have := Nat.sInf_le (show y ∈ T sa sb n from ⟨hy0, h.1, h.2⟩)
  rw [← sb_eq] at this
  omega

theorem sa0 : sa 0 = 1 := by rw [sa]
theorem sa1 : sa 1 = 2 := by rw [sa]
theorem sa2 (n : ℕ) : sa (n + 2) = sa (n + 1) + sa n + sb n + 2 * (n + 2) := by rw [sa]

theorem sb_pos (n : ℕ) : 0 < sb n := (sb_mem n).1

theorem sa_mono : StrictMono sa := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | k
  · rw [sa0, sa1]; omega
  · rw [sa2]; have := sb_pos k; omega

theorem sb0 : sb 0 = 3 := by
  have hm := sb_mem 0
  have h1 : sb 0 ≠ 1 := fun h => hm.2.1 0 (by omega) (by rw [sa0, h])
  have h2 : sb 0 ≠ 2 := fun h => hm.2.1 1 (by omega) (by rw [sa1, h])
  have h3 : sb 0 ≤ 3 := by
    rw [sb_eq]
    refine Nat.sInf_le ⟨by omega, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    intro i hi
    interval_cases i
    · rw [sa0]; omega
    · rw [sa1]; omega
  have := hm.1
  omega

theorem sb_lt_sa (n : ℕ) : sb n < sa (n + 2) := by
  rw [sa2]; omega

theorem sb_mono : StrictMono sb := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_contra hc
  have hm := sb_mem (n + 1)
  have hne : sb n ≠ sb (n + 1) := hm.2.2 n (by omega)
  rcases sb_min n (sb (n + 1)) hm.1 (by omega) with ⟨i, hi, h⟩ | ⟨j, hj, h⟩
  · exact hm.2.1 i (by omega) h
  · exact hm.2.2 j (by omega) h

theorem exists_sol : IsSolution sa sb := by
  refine ⟨sa_mono, sb_mono, ?_, sa0, sa1, sb0, ?_⟩
  · intro m hm
    constructor
    · rintro ⟨i, rfl⟩ ⟨j, hj⟩
      rcases le_or_gt i (j + 1) with hij | hij
      · exact (sb_mem j).2.1 i hij hj.symm
      · have h1 := sa_mono.monotone (show j + 2 ≤ i by omega)
        have := sb_lt_sa j
        omega
    · intro hb
      have hle : m + 1 ≤ sb (m + 1) := by
        have := sb_mono.id_le (m + 1); simpa using this
      rcases sb_min (m + 1) m hm (by omega) with ⟨i, _, h⟩ | ⟨j, _, h⟩
      · exact ⟨i, h⟩
      · exact absurd ⟨j, h⟩ hb
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [sa2]
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]

theorem sol_eq (a b : ℕ → ℕ) (h : IsSolution a b) (n : ℕ) : b n = sInf (T a b n) := by
  obtain ⟨ha, hb, hc, h0, h1, h2, hr⟩ := h
  have hlt : b n < a (n + 2) := by
    have := hr (n + 2) (by omega)
    simp only [show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel] at this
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
        rcases le_or_gt i (n + 1) with hi | hi
        · exact hxa i hi rfl
        · have := ha.monotone (show n + 2 ≤ i by omega)
          omega
  exact hL.csInf_eq.symm

theorem T_congr (a b a' b' : ℕ → ℕ) (n : ℕ) (h1 : ∀ i ≤ n + 1, a i = a' i)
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

/-- For a solution, a(n+2) is fixed by a(n+1), a(n) and b(n). -/
theorem rec2 (a b : ℕ → ℕ) (h : IsSolution a b) (n : ℕ) :
    a (n + 2) = a (n + 1) + a n + b n + 2 * (n + 2) := by
  have := h.2.2.2.2.2.2 (n + 2) (by omega)
  simp only [show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel] at this
  omega

theorem unique (a b a' b' : ℕ → ℕ) (h : IsSolution a b) (h' : IsSolution a' b') :
    a = a' ∧ b = b' := by
  have key : ∀ n, (∀ i ≤ n + 1, a i = a' i) ∧ (∀ j ≤ n, b j = b' j) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · interval_cases i
        · exact h.2.2.2.1.trans h'.2.2.2.1.symm
        · exact h.2.2.2.2.1.trans h'.2.2.2.2.1.symm
      · obtain rfl : j = 0 := by omega
        exact h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1.symm
    | succ n ih =>
      obtain ⟨iha, ihb⟩ := ih
      have ha2 : a (n + 2) = a' (n + 2) := by
        rw [rec2 a b h, rec2 a' b' h', iha (n + 1) le_rfl, iha n (by omega), ihb n le_rfl]
      have ha : ∀ i ≤ n + 2, a i = a' i := fun i hi => by
        rcases Nat.lt_or_ge i (n + 2) with hi' | hi'
        · exact iha i (by omega)
        · obtain rfl : i = n + 2 := by omega
          exact ha2
      refine ⟨ha, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · exact ihb j (by omega)
      · obtain rfl : j = n + 1 := by omega
        rw [sol_eq a b h, sol_eq a' b' h', T_congr a b a' b' (n + 1) ha]
        intro j hj
        exact ihb j (by omega)
  exact ⟨funext fun i => (key i).1 i (by omega), funext fun i => (key i).2 i le_rfl⟩

end A294538c2Claim

theorem OMA.solution : type_of% @OMA.S_oeis_a294538_c2.main :=
  ⟨A294538c2Proof.parent_main, ⟨_, _, A294538c2Claim.exists_sol⟩, A294538c2Claim.unique⟩
