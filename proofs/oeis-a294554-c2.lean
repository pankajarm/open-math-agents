import OMAStatements.S_oeis_a294554_c2

-- Problem: OEIS A294554. Statement: statements/oeis-a294554-c2.lean (OMA.S_oeis_a294554_c2.main).
-- Credit: conjunct (i) is the merged parent proof of oeis-a294554 (PR #27142, @rexmhall09, latest
-- credit record; statement by @schulzee), copied unchanged as `parent_main`. Conjuncts (ii)
-- existence and (iii) uniqueness are this edition's own (the greedy construction of the lane 6
-- editions oeis-a294367-c2 / oeis-a294547-c2 / oeis-a294555-c2, adapted to this equation).

namespace A294554c2Proof

section parent
open goldenRatio Real Filter

theorem parent_main :
    ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
    (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
    a 0 = 1 → a 1 = 2 → b 0 = 3 →
    (∀ n : ℕ, 2 ≤ n → a n = a (n - 1) + a (n - 2) + b (n - 1) + b (n - 2) + 2) →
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
    lia +mbtc
  have p := one_lt_goldenRatio
  apply tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm ?_ (by
    simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 2 p).comp
      (tendsto_add_atTop_nat 2)).const_mul (4 * φ^2)))
  intro n
  have H n : 0 < φ ^ n ∧ φ ^ n ≤ a n ∧ |a (n+1) - a n * φ| ≤ 4 * (n+2)^2 ∧
      φ < 2 ∧ φ ^ n * φ ≤ a (n+1) ∧ b n ≤ 2 * n + 3 := by
    induction' n with n <;> rify [abs_le, pow_succ] at * <;> split_ands <;>
      nlinarith [P n, Q n, goldenRatio_sq, show 0 ≤ (b n : ℝ) + b (n+1) by positivity]
  have ⟨q, g, t, _⟩ := H n
  rw [div_sub' (q.trans_le g).ne', norm_div, Real.norm_natCast]
  exact (div_le_div₀ (by positivity) t q g).trans_eq (by rw [pow_add]; field_simp)

end parent

open OMA.S_oeis_a294554_c2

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
  | 1 => 2
  | n + 2 => sa (n + 1) + sa n + sb (n + 1) + sb n + 2
  termination_by n => 2 * n
noncomputable def sb : ℕ → ℕ
  | 0 => 3
  | n + 1 =>
    sInf {x | 0 < x ∧ (∀ i : Fin (n + 2), sa i.val ≠ x) ∧ (∀ j : Fin (n + 1), sb j.val ≠ x)}
  termination_by n => 2 * n + 1
  decreasing_by
    all_goals omega
end

theorem sb_eq (n : ℕ) : sb (n + 1) = sInf (T sa sb (n + 1)) := by
  rw [sb]
  congr 1
  ext x
  simp only [T, Set.mem_ofPred_eq, Fin.forall_iff, Nat.lt_succ_iff]

theorem sb_mem (n : ℕ) : sb (n + 1) ∈ T sa sb (n + 1) := by
  rw [sb_eq]; exact Nat.sInf_mem (T_ne _ _ (n + 1))

theorem sb_min (n y : ℕ) (hy0 : 0 < y) (hy : y < sb (n + 1)) :
    (∃ i ≤ n + 1, sa i = y) ∨ (∃ j < n + 1, sb j = y) := by
  by_contra h
  push Not at h
  have := Nat.sInf_le (show y ∈ T sa sb (n + 1) from ⟨hy0, h.1, h.2⟩)
  rw [← sb_eq] at this
  omega

theorem sa0 : sa 0 = 1 := by rw [sa]
theorem sa1 : sa 1 = 2 := by rw [sa]
theorem sa2 (n : ℕ) : sa (n + 2) = sa (n + 1) + sa n + sb (n + 1) + sb n + 2 := by rw [sa]
theorem sb0 : sb 0 = 3 := by rw [sb]

theorem sb_pos (n : ℕ) : 0 < sb n := by
  rcases n with _ | k
  · rw [sb0]; omega
  · exact (sb_mem k).1

theorem sb_mono : StrictMono sb := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | k
  · have hm := sb_mem 0
    have h1 := hm.2.1 0 (by omega)
    have h2 := hm.2.1 1 (by omega)
    have h3 := hm.2.2 0 (by omega)
    have h4 := hm.1
    rw [sa0] at h1
    rw [sa1] at h2
    rw [sb0] at h3 ⊢
    omega
  · by_contra hc
    have hm := sb_mem (k + 1)
    have hne : sb (k + 1) ≠ sb (k + 1 + 1) := hm.2.2 (k + 1) (by omega)
    rcases sb_min k (sb (k + 1 + 1)) hm.1 (by omega) with ⟨i, hi, h⟩ | ⟨j, hj, h⟩
    · exact hm.2.1 i (by omega) h
    · exact hm.2.2 j (by omega) h

theorem sb_ge (n : ℕ) : 3 ≤ sb n := by
  have := sb_mono.monotone (Nat.zero_le n); rw [sb0] at this; exact this

theorem sa_mono : StrictMono sa := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | k
  · rw [sa0, sa1]; omega
  · rw [sa2]
    have := sb_ge (k + 1)
    have := sb_mono (show k < k + 1 by omega)
    have := sb_mono (show 0 < k + 1 by omega)
    rw [sb0] at this
    omega

theorem sb_lt_sa (n : ℕ) : sb (n + 1) < sa (n + 2) := by
  rw [sa2]
  have := sb_mono (show n < n + 1 by omega)
  have := sa_mono.monotone (show 1 ≤ n + 1 by omega)
  rw [sa1] at this
  omega

theorem three_lt_sa2 : 3 < sa 2 := by
  have h := sa2 0
  have := sb_mono (show 0 < 1 by omega)
  simp only [Nat.zero_add, sa0, sa1, sb0] at h this
  omega

theorem exists_sol : IsSol sa sb := by
  refine ⟨sa_mono, sb_mono, ?_, sa0, sa1, sb0, ?_⟩
  · intro m hm
    constructor
    · rintro ⟨i, rfl⟩ ⟨j, hj⟩
      rcases j with _ | k
      · rw [sb0] at hj
        rcases i with _ | _ | i
        · rw [sa0] at hj; omega
        · rw [sa1] at hj; omega
        · have := sa_mono.monotone (show 2 ≤ i + 1 + 1 by omega)
          have := three_lt_sa2
          omega
      · rcases le_or_gt i (k + 1) with hij | hij
        · exact (sb_mem k).2.1 i hij hj.symm
        · have h1 := sa_mono.monotone (show k + 2 ≤ i by omega)
          have := sb_lt_sa k
          omega
    · intro hb
      have hle : m + 1 ≤ sb (m + 1) := sb_mono.id_le (m + 1)
      rcases sb_min m m hm (by omega) with ⟨i, _, h⟩ | ⟨j, _, h⟩
      · exact ⟨i, h⟩
      · exact absurd ⟨j, h⟩ hb
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have e := sa2 k
    have := sb_mono (show k < k + 1 by omega)
    have := sb_ge k
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at ⊢
    omega

theorem sol_eq (a b : ℕ → ℕ) (h : IsSol a b) (n : ℕ) : b (n + 1) = sInf (T a b (n + 1)) := by
  obtain ⟨ha, hb, hc, h0, h1, h2, hr⟩ := h
  have hlt : b (n + 1) < a (n + 2) := by
    have e := hr (n + 2) (by omega)
    simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at e
    have := hb (show n < n + 1 by omega)
    have := ha.monotone (show 1 ≤ n + 1 by omega)
    omega
  have hpos : 0 < b (n + 1) := by
    have := hb (show 0 < n + 1 by omega); omega
  have hL : IsLeast (T a b (n + 1)) (b (n + 1)) := by
    refine ⟨⟨hpos, ?_, ?_⟩, ?_⟩
    · intro i _ hi
      exact (hc (b (n + 1)) hpos).1 ⟨i, hi⟩ ⟨n + 1, rfl⟩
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
      have hbn : b (n + 1) = b' (n + 1) := by
        rw [sol_eq a b h, sol_eq a' b' h', T_congr a b a' b' (n + 1) iha
          (fun j hj => ihb j (by omega))]
      have han : a (n + 2) = a' (n + 2) := by
        have e := h.2.2.2.2.2.2 (n + 2) (by omega)
        have e' := h'.2.2.2.2.2.2 (n + 2) (by omega)
        simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at e e'
        have q1 := iha (n + 1) le_rfl
        have q2 := iha n (by omega)
        have q3 := ihb n le_rfl
        omega
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_ge i (n + 2) with h2 | h2
        · exact iha i (by omega)
        · obtain rfl : i = n + 2 := by omega
          exact han
      · rcases Nat.lt_or_ge j (n + 1) with h2 | h2
        · exact ihb j (by omega)
        · obtain rfl : j = n + 1 := by omega
          exact hbn
  exact ⟨funext fun i => (key i).1 i (by omega), funext fun i => (key i).2 i le_rfl⟩

end A294554c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a294554_c2.main :=
  ⟨A294554c2Proof.parent_main, ⟨_, _, A294554c2Proof.exists_sol⟩, A294554c2Proof.unique⟩
