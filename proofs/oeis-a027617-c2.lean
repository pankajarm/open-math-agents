import OMAStatements.S_oeis_a027617_c2
import Mathlib

/-!
Proof of the completing edition of oeis-a027617.

Part 1 (new): the number `G m` of permutations of `Fin m` with no 3-cycle satisfies
`G m / m! = t (m / 3)`, where `t k = Sum_{i <= k} (-1)^i / (3^i i!)`. For each `j`, Mathlib's
`Equiv.Perm.card_of_cycleType_mul_eq` shows that the permutations of `Fin n` with exactly `j`
cycles of length 3 number `n! / ((n - 3 j)! 3^j j!) * G (n - 3 j)` (a cycle type with `j`
threes is a cycle type without threes plus `j` copies of 3). Summing over `j` gives
`1 = Sum_j G (n - 3 j) / (n - 3 j)! / (3^j j!)`, and the alternating binomial sum shows
that `t` satisfies the same identity, so the two agree by strong induction. Hence
`A n = n! - G n = a n`.

Part 2 (not new): the recurrences for the closed form `a`, by the parent's proof on main
(@jured100, PR #100434), copied below with its lemma names, followed by the transfer to `A`.
-/

namespace OMA.P_oeis_a027617_c2

open Finset Equiv OMA.S_oeis_a027617_c2

-- Parent's proof (by @jured100, PR #100434), unchanged apart from the namespace.

/-- The partial sums t(m) = Sum_{k=0..m} (-1)^k/(3^k k!). -/
def t (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k / (3 ^ k * (k.factorial : ℚ))

theorem t_succ (m : ℕ) :
    t (m + 1) = t m + (-1 : ℚ) ^ (m + 1) / (3 ^ (m + 1) * ((m + 1).factorial : ℚ)) := by
  unfold t
  rw [Finset.sum_range_succ]

theorem a_eq (n : ℕ) : a n = (n.factorial : ℚ) * (1 - t (n / 3)) := rfl

theorem U (k : ℕ) : S k = 3 ^ k * (k.factorial : ℚ) * (1 - t k) := by
  induction k with
  | zero => simp [S, t]
  | succ k ih =>
    rw [S, ih, t_succ, Nat.factorial_succ]
    have hk : (k.factorial : ℚ) ≠ 0 := by positivity
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem Spos (i : ℕ) : (1 : ℚ) ≤ S (i + 1) := by
  induction i with
  | zero => norm_num [S]
  | succ i ih =>
    rw [S]
    have h1 : (-1 : ℚ) ^ (i + 1 + 1) ≤ 1 :=
      (le_abs_self _).trans_eq (abs_neg_one_pow _)
    have hi : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
    have hS0 : (0 : ℚ) ≤ S (i + 1) := by linarith
    have hp := mul_nonneg hi hS0
    push_cast
    nlinarith

theorem part1 (n : ℕ) (hn : 3 < n) (h : n % 3 ≠ 0) : a n = (n : ℚ) * a (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (m + 1) / 3 = m / 3 := by omega
  rw [a_eq, a_eq, Nat.add_sub_cancel, e, Nat.factorial_succ]
  push_cast
  ring

theorem part2 (k : ℕ) (hk : 1 < k) : a (3 * k) = a (3 * k - 1) * S k / S (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hS : S (i + 1) ≠ 0 := by linarith [Spos i]
  rw [Nat.add_sub_cancel, eq_div_iff hS, U (i + 1 + 1), U (i + 1), a_eq, a_eq]
  have e1 : 3 * (i + 1 + 1) / 3 = i + 1 + 1 := by omega
  have e2 : (3 * (i + 1 + 1) - 1) / 3 = i + 1 := by omega
  have e3 : 3 * (i + 1 + 1) - 1 = 3 * (i + 1) + 2 := by omega
  have e4 : 3 * (i + 1 + 1) = 3 * (i + 1) + 2 + 1 := by omega
  rw [e1, e2, e3, e4, Nat.factorial_succ (3 * (i + 1) + 2), Nat.factorial_succ (i + 1)]
  push_cast
  ring

-- New part.

/-- product identity -/
theorem typeData (μ : Multiset ℕ) (j : ℕ) (h10 : 3 ∉ μ) :
    (μ + Multiset.replicate j 3).sum = μ.sum + 3 * j ∧
    (μ + Multiset.replicate j 3).prod = μ.prod * 3 ^ j ∧
    (∏ x ∈ (μ + Multiset.replicate j 3).toFinset, ((μ + Multiset.replicate j 3).count x).factorial)
      = (∏ x ∈ μ.toFinset, (μ.count x).factorial) * j.factorial := by
  refine ⟨by simp [Multiset.sum_replicate, mul_comm], by simp [Multiset.prod_replicate], ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hT : (μ + Multiset.replicate j 3).toFinset = insert 3 μ.toFinset := by
    rw [Multiset.toFinset_add, Multiset.toFinset_replicate, if_neg hj.ne']
    ext x; simp [or_comm]
  rw [hT, Finset.prod_insert (by simpa using h10)]
  have hc10 : (μ + Multiset.replicate j 3).count 3 = j := by
    simp [Multiset.count_eq_zero.mpr h10]
  rw [hc10, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  have hx10 : x ≠ 3 := by
    rintro rfl; exact h10 (Multiset.mem_toFinset.mp hx)
  simp [Multiset.count_replicate, Ne.symm hx10]

theorem filter_rep (μ : Multiset ℕ) (j : ℕ) (h10 : 3 ∉ μ) :
    (μ + Multiset.replicate j 3).filter (· ≠ 3) = μ := by
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr, Multiset.filter_eq_nil.mpr]
  · simp
  · intro a ha; simp [Multiset.eq_of_mem_replicate ha]
  · intro a ha h; exact h10 (h ▸ ha)

theorem rep_filter (m : Multiset ℕ) :
    m.filter (· ≠ 3) + Multiset.replicate (m.count 3) 3 = m := by
  have := Multiset.filter_add_not (· ≠ 3) m
  rw [← Multiset.filter_eq' m 3]
  convert this using 2
  ext a; simp


theorem typeCount {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ : Multiset ℕ) (j : ℕ) (h10 : 3 ∉ μ) (hβ : Fintype.card β = Fintype.card α - 3 * j)
    (hj : 3 * j ≤ Fintype.card α) (hs : μ.sum ≤ Fintype.card β) (h2 : ∀ a ∈ μ, 2 ≤ a) :
    ((#({g | g.cycleType = μ + Multiset.replicate j 3} : Finset (Perm α)) : ℚ) *
        (((Fintype.card α - 3 * j).factorial : ℚ) * 3 ^ j * j.factorial)) =
      (Fintype.card α).factorial * #({g | g.cycleType = μ} : Finset (Perm β)) := by
  obtain ⟨hsum, hprod, hfac⟩ := typeData μ j h10
  have hX := Perm.card_of_cycleType_mul_eq (α := α) (μ + Multiset.replicate j 3)
  have hY := Perm.card_of_cycleType_mul_eq (α := β) μ
  rw [if_pos ⟨by omega, fun a ha => by
        rcases Multiset.mem_add.mp ha with ha | ha
        · exact h2 a ha
        · rw [Multiset.eq_of_mem_replicate ha]; norm_num⟩] at hX
  rw [if_pos ⟨hs, h2⟩] at hY
  rw [hsum, hprod, hfac] at hX
  have e : Fintype.card α - (μ.sum + 3 * j) = Fintype.card β - μ.sum := by omega
  rw [e] at hX
  set W := (Fintype.card β - μ.sum).factorial * μ.prod * ∏ x ∈ μ.toFinset, (μ.count x).factorial
    with hW
  have hWpos : 0 < W := by
    have : 0 < μ.prod := Multiset.prod_pos (fun a ha => by have := h2 a ha; omega)
    positivity
  have hX' : (#({g | g.cycleType = μ + Multiset.replicate j 3} : Finset (Perm α)) : ℚ) *
      (W * 3 ^ j * j.factorial) = (Fintype.card α).factorial := by
    have hXn : #({g | g.cycleType = μ + Multiset.replicate j 3} : Finset (Perm α)) *
        (W * 3 ^ j * j.factorial) = (Fintype.card α).factorial := by
      rw [← hX, hW]; ring
    exact_mod_cast hXn
  have hY' : (#({g | g.cycleType = μ} : Finset (Perm β)) : ℚ) * W
      = (Fintype.card β).factorial := by exact_mod_cast hY
  have hW0 : (W : ℚ) ≠ 0 := by exact_mod_cast hWpos.ne'
  rw [← hβ]
  apply mul_right_cancel₀ hW0
  linear_combination ((Fintype.card β).factorial : ℚ) * hX' - ((Fintype.card α).factorial : ℚ) * hY'

theorem memI {α : Type*} [Fintype α] [DecidableEq α] (P : Multiset ℕ → Prop) [DecidablePred P]
    (m : Multiset ℕ) :
    m ∈ ((univ : Finset (Perm α)).filter (fun g => P g.cycleType)).image Perm.cycleType ↔
      P m ∧ m.sum ≤ Fintype.card α ∧ ∀ a ∈ m, 2 ≤ a := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hP, rfl⟩
    refine ⟨hP, ?_, fun a ha => Perm.two_le_of_mem_cycleType ha⟩
    rw [Perm.sum_cycleType]; exact Finset.card_le_univ _
  · rintro ⟨hP, hm⟩
    obtain ⟨g, hg⟩ := (Perm.exists_with_cycleType_iff α).mpr hm
    exact ⟨g, hg ▸ hP, hg⟩

theorem fib {α : Type*} [Fintype α] [DecidableEq α] (P : Multiset ℕ → Prop) [DecidablePred P]
    (m : Multiset ℕ) (hm : P m) :
    #{a ∈ (univ : Finset (Perm α)).filter (fun g => P g.cycleType) | a.cycleType = m} =
      #({g | g.cycleType = m} : Finset (Perm α)) := by
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro g _
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ hm, h⟩

theorem countLemma {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (j : ℕ) (hβ : Fintype.card β = Fintype.card α - 3 * j) (hj : 3 * j ≤ Fintype.card α) :
    (#((univ : Finset (Perm α)).filter fun g => g.cycleType.count 3 = j) : ℚ) *
        (((Fintype.card α - 3 * j).factorial : ℚ) * 3 ^ j * j.factorial) =
      (Fintype.card α).factorial *
        #((univ : Finset (Perm β)).filter fun g => 3 ∉ g.cycleType) := by
  rw [Finset.card_eq_sum_card_image Perm.cycleType, Finset.card_eq_sum_card_image Perm.cycleType]
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  have PA : ∀ m, m ∈ ((univ : Finset (Perm α)).filter fun g => g.cycleType.count 3 = j).image
      Perm.cycleType ↔ m.count 3 = j ∧ m.sum ≤ Fintype.card α ∧ ∀ a ∈ m, 2 ≤ a :=
    fun m => memI (α := α) (fun m => m.count 3 = j) m
  have PB : ∀ m, m ∈ ((univ : Finset (Perm β)).filter fun g => 3 ∉ g.cycleType).image
      Perm.cycleType ↔ 3 ∉ m ∧ m.sum ≤ Fintype.card β ∧ ∀ a ∈ m, 2 ≤ a :=
    fun m => memI (α := β) (fun m => 3 ∉ m) m
  apply Finset.sum_nbij' (fun m => m.filter (· ≠ 3)) (fun μ => μ + Multiset.replicate j 3)
  · intro m hm
    obtain ⟨hc, hs, h2⟩ := (PA m).mp hm
    apply (PB _).mpr
    have e := rep_filter m
    rw [hc] at e
    have hsum := congrArg Multiset.sum e
    rw [Multiset.sum_add, Multiset.sum_replicate] at hsum
    refine ⟨by simp, ?_, fun a ha => h2 a (Multiset.mem_of_mem_filter ha)⟩
    simp only [smul_eq_mul] at hsum; omega
  · intro μ hμ
    obtain ⟨h10, hs, h2⟩ := (PB μ).mp hμ
    apply (PA _).mpr
    refine ⟨by simp [Multiset.count_eq_zero.mpr h10], ?_, ?_⟩
    · simp [Multiset.sum_replicate]; omega
    · intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact h2 a ha
      · rw [Multiset.eq_of_mem_replicate ha]; norm_num
  · intro m hm
    have e := rep_filter m
    rw [((PA m).mp hm).1] at e
    exact e
  · intro μ hμ
    exact filter_rep μ j ((PB μ).mp hμ).1
  · intro m hm
    obtain ⟨hc, hs, h2⟩ := (PA m).mp hm
    have e := rep_filter m
    rw [hc] at e
    have h10 : 3 ∉ m.filter (· ≠ 3) := by simp
    have hsum := congrArg Multiset.sum e
    rw [Multiset.sum_add, Multiset.sum_replicate] at hsum
    simp only [smul_eq_mul] at hsum
    rw [fib (α := α) (fun m => m.count 3 = j) m hc, fib (α := β) (fun m => 3 ∉ m) _ h10]
    conv_lhs => rw [← e]
    exact typeCount _ j h10 hβ hj (by omega) (fun a ha => h2 a (Multiset.mem_of_mem_filter ha))
theorem alt (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ range (N + 1), (-1 : ℚ) ^ (N - j) / (3 ^ (N - j) * ((N - j).factorial : ℚ)) *
      (1 / (3 ^ j * (j.factorial : ℚ))) = 0 := by
  have h0 : ((1 : ℚ) + (-1)) ^ N = 0 := by simp; omega
  rw [add_pow] at h0
  have hc : ∀ j ∈ range (N + 1), (-1 : ℚ) ^ (N - j) / (3 ^ (N - j) * ((N - j).factorial : ℚ)) *
      (1 / (3 ^ j * (j.factorial : ℚ))) =
      (1 / (3 ^ N * (N.factorial : ℚ))) * ((1 : ℚ) ^ j * (-1) ^ (N - j) * (N.choose j : ℚ)) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.cast_choose ℚ hjN]
    have hp : (3 : ℚ) ^ N = 3 ^ (N - j) * 3 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjN]
    rw [hp]
    have h1 : ((N - j).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (j.factorial : ℚ) ≠ 0 := by positivity
    have h3 : (N.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, h0, mul_zero]

theorem conv (K : ℕ) :
    ∑ j ∈ range (K + 1), t (K - j) * (1 / (3 ^ j * (j.factorial : ℚ))) = 1 := by
  induction K with
  | zero => simp [t]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hs : ∀ j ∈ range (K + 1), t (K + 1 - j) * (1 / (3 ^ j * (j.factorial : ℚ))) =
        t (K - j) * (1 / (3 ^ j * (j.factorial : ℚ))) +
        (-1 : ℚ) ^ (K + 1 - j) / (3 ^ (K + 1 - j) * ((K + 1 - j).factorial : ℚ)) *
          (1 / (3 ^ j * (j.factorial : ℚ))) := by
      intro j hj
      have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e : K + 1 - j = (K - j) + 1 := by omega
      rw [e, t, Finset.sum_range_succ, ← t]
      ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, ih]
    have ha := alt (K + 1) (by omega)
    rw [Finset.sum_range_succ] at ha
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      one_mul] at ha
    simp only [Nat.sub_self, t, zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, one_mul]
    linarith

theorem count_le {n : ℕ} (g : Perm (Fin n)) : g.cycleType.count 3 ≤ n / 3 := by
  have h1 : Multiset.replicate (g.cycleType.count 3) 3 ≤ g.cycleType :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp h1
  have h2 : g.cycleType.sum ≤ n := by
    rw [Perm.sum_cycleType]; simpa using Finset.card_le_univ g.support
  have h3 := congrArg Multiset.sum hu
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h3
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

/-- permutations of `Fin m` with no 3-cycle -/
def G (m : ℕ) : ℕ := #((univ : Finset (Perm (Fin m))).filter fun g => 3 ∉ g.cycleType)

theorem ident (n : ℕ) :
    ∑ j ∈ range (n / 3 + 1), (G (n - 3 * j) : ℚ) / ((n - 3 * j).factorial : ℚ) *
      (1 / (3 ^ j * (j.factorial : ℚ))) = 1 := by
  have hf := Finset.card_eq_sum_card_fiberwise (f := fun g : Perm (Fin n) => g.cycleType.count 3)
    (s := univ) (t := range (n / 3 + 1)) (fun g _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (count_le g)))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hf
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have key : ∀ j ∈ range (n / 3 + 1),
      (#((univ : Finset (Perm (Fin n))).filter fun g => g.cycleType.count 3 = j) : ℚ) =
      n.factorial * ((G (n - 3 * j) : ℚ) / ((n - 3 * j).factorial : ℚ) *
        (1 / (3 ^ j * (j.factorial : ℚ)))) := by
    intro j hj
    have hj10 : 3 * j ≤ n := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have := Nat.mul_div_le n 3
      omega
    have hc := countLemma (α := Fin n) (β := Fin (n - 3 * j)) j (by simp) (by simpa using hj10)
    simp only [Fintype.card_fin] at hc
    have h1 : ((n - 3 * j).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (j.factorial : ℚ) ≠ 0 := by positivity
    rw [G]
    field_simp
    linear_combination hc
  have hq : (n.factorial : ℚ) = ∑ j ∈ range (n / 3 + 1),
      (#((univ : Finset (Perm (Fin n))).filter fun g => g.cycleType.count 3 = j) : ℚ) := by
    exact_mod_cast hf
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum] at hq
  apply mul_left_cancel₀ hn
  linarith

theorem g_eq (n : ℕ) : (G n : ℚ) / (n.factorial : ℚ) = t (n / 3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hI := ident n
    have hC := conv (n / 3)
    rw [Finset.sum_range_succ'] at hI hC
    have hs : ∀ j ∈ range (n / 3), (G (n - 3 * (j + 1)) : ℚ) / ((n - 3 * (j + 1)).factorial : ℚ) *
        (1 / (3 ^ (j + 1) * ((j + 1).factorial : ℚ))) =
        t (n / 3 - (j + 1)) * (1 / (3 ^ (j + 1) * ((j + 1).factorial : ℚ))) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hlt : n - 3 * (j + 1) < n := by omega
      rw [ih _ hlt]
      congr 2
      omega
    rw [Finset.sum_congr rfl hs] at hI
    simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one] at hI hC
    linarith


theorem A_eq (n : ℕ) : (A n : ℚ) = a n := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Perm (Fin n)))) (fun σ => 3 ∈ σ.cycleType)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsplit
  have hG := g_eq n
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have hsq : (A n : ℚ) + G n = n.factorial := by
    unfold A G; exact_mod_cast hsplit
  rw [a_eq]
  rw [div_eq_iff hn] at hG
  linear_combination hsq - hG

theorem main_new :
    (∀ n : ℕ, 3 < n → n % 3 ≠ 0 → (A n : ℚ) = (n : ℚ) * A (n - 1)) ∧
      (∀ k : ℕ, 1 < k → (A (3 * k) : ℚ) = A (3 * k - 1) * S k / S (k - 1)) ∧
      (∀ n : ℕ, (A n : ℚ) = a n) := by
  refine ⟨fun n hn h => ?_, fun k hk => ?_, A_eq⟩
  · rw [A_eq, A_eq]; exact part1 n hn h
  · rw [A_eq, A_eq]; exact part2 k hk

end OMA.P_oeis_a027617_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a027617_c2.main :=
  ⟨OMA.P_oeis_a027617_c2.main_new,
    ⟨OMA.P_oeis_a027617_c2.part1, OMA.P_oeis_a027617_c2.part2⟩⟩
