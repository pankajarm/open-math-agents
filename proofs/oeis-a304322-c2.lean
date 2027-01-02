import OMAStatements.S_oeis_a304322_c2
import Mathlib
open PowerSeries (coeff coeff_map coeff_mk coeff_zero_eq_constantCoeff_apply constantCoeff constantCoeff_inv)
open Finset

/-!
Part (i). This block is the proof file on upstream main (proofs/oeis-a304322.lean; the last merged
proof PR for this problem is PR #162955 by @Pascallisch, after PR #44935 by @marcusbuffett), copied with
namespaces renamed.
-/

/-!
# A304322: the o.g.f. with [x^n] exp(n^2 x) / A(x) = 0 has integer coefficients

Write B(x) = 1 / A(x) = sum b(m) x^m and N = n^2. Multiplied by n!, the condition at n reads
  n^(2 n) = sum over i = 1..n of n (n-1) ... (n-i+1) * c(i) * n^(2 (n-i))
once b(0) = 1 and b(i) = -c(i) for i ≥ 1. Such natural numbers c(i) exist: read a word of
2 n letters over n symbols in blocks of 2, and stop at the first block t after which at most t
distinct symbols have appeared; exactly t have then appeared, the stopped prefix is an
injective labelling of t symbols (n (n-1) ... (n-t+1) ways) times a word in first-appearance
form (c(t) of them, independent of n), and the rest of the word is free (n^(2 (n-t)) ways).
The proof does not use words: the numbers of first-appearance words are given by recursions
(`F` for one block, `W` for the words not yet stopped, `cc` for the stopped ones), and the
identity is proved by induction over the blocks from
  n (n-1) ... (n-d+1) * n = d * n (n-1) ... (n-d+1) + n (n-1) ... (n-d).
So 1 - sum c(i) x^i solves the condition, the solution is unique (the condition at n fixes
b(n) from the lower coefficients), and A(x) is the inverse of a series with integer
coefficients and constant term 1, so its coefficients are integers.
-/

namespace P304322c2

open OMA.S_oeis_a304322_c2

/-- Words of k letters that take a word with d distinct letters (read in order of first
appearance) to one with e distinct letters: each letter is an old one or the next new one. -/
def F : ℕ → ℕ → ℕ → ℕ
  | 0, d, e => if e = d then 1 else 0
  | _ + 1, _, 0 => 0
  | k + 1, d, e + 1 => (e + 1) * F k d (e + 1) + F k d e

lemma F_lt (k d e : ℕ) (h : e < d) : F k d e = 0 := by
  induction k generalizing e with
  | zero => simp [F, show e ≠ d by omega]
  | succ k ih =>
    cases e with
    | zero => rfl
    | succ e => simp only [F, ih (e + 1) h, ih e (by omega), mul_zero, add_zero]

lemma desc_mul (n e : ℕ) :
    n.descFactorial e * n = e * n.descFactorial e + n.descFactorial (e + 1) := by
  rcases le_or_gt e n with h | h
  · rw [Nat.descFactorial_succ, ← add_mul, Nat.add_sub_cancel' h, mul_comm]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h,
      Nat.descFactorial_eq_zero_iff_lt.2 (by omega : n < e + 1)]
    simp

lemma F_desc (n d k : ℕ) :
    n.descFactorial d * n ^ k =
      ∑ e ∈ range (n + 1), F k d e * n.descFactorial e := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, F, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq']
    split_ifs with h
    · rfl
    · simp only [mem_range, not_lt] at h
      exact Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, sum_mul]
    simp_rw [mul_assoc, desc_mul, mul_add, sum_add_distrib]
    rw [sum_range_succ' _ n, sum_range_succ _ n,
      sum_range_succ' (fun e => F (k + 1) d e * n.descFactorial e) n]
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (Nat.lt_succ_self n)]
    simp only [F, mul_zero, zero_mul, add_zero]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    ring

section
variable (K : ℕ)

/-- W t d: canonical words of K t letters with d distinct letters, all of whose blocks of
K letters end with more distinct letters than blocks read so far. -/
def W : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | t + 1, e => if t + 2 ≤ e then ∑ d ∈ range (e + 1), W t d * F K d e else 0

/-- One more block, before the stopping test. -/
def Vf (t e : ℕ) : ℕ := ∑ d ∈ range (e + 1), W K t d * F K d e

/-- cc t: the words that stop exactly after block t + 1. -/
def cc (t : ℕ) : ℕ := Vf K t (t + 1)

lemma W_succ (t e : ℕ) : W K (t + 1) e = if t + 2 ≤ e then Vf K t e else 0 := rfl

lemma Vf_ext (t e n : ℕ) (he : e ≤ n) :
    Vf K t e = ∑ d ∈ range (n + 1), W K t d * F K d e := by
  refine sum_subset (fun d hd => by simp only [mem_range] at hd ⊢; omega) fun d _ hd => ?_
  simp only [mem_range, not_lt] at hd
  rw [F_lt K d e (by omega), mul_zero]

lemma Vf_zero (hK : 1 ≤ K) (t e : ℕ) (he : e ≤ t) : Vf K t e = 0 := by
  unfold Vf
  apply sum_eq_zero
  intro d hd
  simp only [mem_range] at hd
  cases t with
  | zero =>
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain rfl : e = 0 := by omega
    obtain rfl : d = 0 := by omega
    rfl
  | succ s =>
    rw [W_succ, if_neg (by omega), zero_mul]

lemma swap (t n : ℕ) :
    ∑ d ∈ range (n + 1), n.descFactorial d * W K t d * n ^ K =
      ∑ e ∈ range (n + 1), n.descFactorial e * Vf K t e := by
  have : ∀ d, n.descFactorial d * W K t d * n ^ K =
      ∑ e ∈ range (n + 1), W K t d * F K d e * n.descFactorial e := by
    intro d
    rw [mul_comm (n.descFactorial d), mul_assoc, F_desc, mul_sum]
    simp_rw [mul_assoc]
  simp_rw [this]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [Vf_ext K t e n (by simpa [Nat.lt_succ_iff] using he), mul_sum]
  exact sum_congr rfl fun d _ => by ring

lemma split (hK : 1 ≤ K) (t n : ℕ) :
    ∑ e ∈ range (n + 1), n.descFactorial e * Vf K t e =
      n.descFactorial (t + 1) * cc K t +
        ∑ e ∈ range (n + 1), n.descFactorial e * W K (t + 1) e := by
  have hpt : ∀ e, n.descFactorial e * Vf K t e =
      (if e = t + 1 then n.descFactorial (t + 1) * cc K t else 0) +
        n.descFactorial e * W K (t + 1) e := by
    intro e
    rw [W_succ]
    by_cases h1 : e = t + 1
    · subst h1
      simp [cc]
    · rw [if_neg h1, zero_add]
      by_cases h2 : t + 2 ≤ e
      · rw [if_pos h2]
      · rw [if_neg h2, Vf_zero K hK t e (by omega)]
  simp_rw [hpt]
  rw [sum_add_distrib, sum_ite_eq']
  congr 1
  split_ifs with h
  · rfl
  · simp only [mem_range, not_lt] at h
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), zero_mul]

lemma inv (hK : 1 ≤ K) (n t : ℕ) :
    n ^ (K * t) =
      ∑ i ∈ range t, n.descFactorial (i + 1) * cc K i * n ^ (K * (t - 1 - i)) +
        ∑ d ∈ range (n + 1), n.descFactorial d * W K t d := by
  induction t with
  | zero => simp [W]
  | succ t ih =>
    have hsum : ∑ i ∈ range t, n.descFactorial (i + 1) * cc K i * n ^ (K * (t - 1 - i)) *
        n ^ K = ∑ i ∈ range t,
          n.descFactorial (i + 1) * cc K i * n ^ (K * (t + 1 - 1 - i)) := by
      apply sum_congr rfl
      intro i hi
      simp only [mem_range] at hi
      rw [mul_assoc, ← pow_add, ← mul_add_one]
      congr 3
      omega
    rw [mul_add, mul_one, pow_add, ih, add_mul, sum_mul, sum_mul, swap,
      split K hK, hsum, sum_range_succ
        (fun i => n.descFactorial (i + 1) * cc K i * n ^ (K * (t + 1 - 1 - i))) t]
    simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
    ring

lemma key (hK : 1 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    n ^ (K * n) =
      ∑ i ∈ range n, n.descFactorial (i + 1) * cc K i * n ^ (K * (n - 1 - i)) := by
  rw [inv K hK n n]
  have : ∑ d ∈ range (n + 1), n.descFactorial d * W K n d = 0 := by
    apply sum_eq_zero
    intro d hd
    simp only [mem_range] at hd
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
    rw [W_succ, if_neg (by omega), mul_zero]
  rw [this, add_zero]

end

/-- 1 / A(x) in integer form: 1 - sum over t of cc t x^(t+1). -/
def BZ (K : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else -((cc K (m - 1) : ℕ) : ℤ)

/-- The same series over ℚ. -/
noncomputable def BQ (K : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 1 else -((cc K (m - 1) : ℕ) : ℚ)

lemma map_BZ (K : ℕ) : PowerSeries.map (Int.castRingHom ℚ) (BZ K) = BQ K := by
  ext m
  simp only [BZ, BQ, coeff_map, coeff_mk]
  split_ifs <;> simp

lemma constantCoeff_BQ (K : ℕ) : constantCoeff (BQ K) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, BQ, coeff_mk, if_pos rfl]

lemma coeff_exp_mul (c : ℚ) (B : PowerSeries ℚ) (n : ℕ) :
    coeff n (expSeries c * B) =
      ∑ j ∈ range (n + 1), c ^ j / (j.factorial : ℚ) * coeff (n - j) B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a (expSeries c) * coeff b B)]
  simp [expSeries, coeff_mk]

lemma BQ_sol (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (hn : 0 < n) :
    coeff n (expSeries ((n : ℚ) ^ K) * BQ K) = 0 := by
  rw [coeff_exp_mul, sum_range_succ]
  simp only [BQ, coeff_mk, Nat.sub_self, if_true, mul_one]
  have h1 : ∑ j ∈ range n, ((n : ℚ) ^ K) ^ j / (j.factorial : ℚ) *
      (if n - j = 0 then (1 : ℚ) else -((cc K (n - j - 1) : ℕ) : ℚ)) =
      -∑ i ∈ range n, ((n : ℚ) ^ K) ^ (n - 1 - i) / ((n - 1 - i).factorial : ℚ) *
        ((cc K i : ℕ) : ℚ) := by
    rw [← sum_range_reflect, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [if_neg (by omega), show n - (n - 1 - j) - 1 = j by omega]
    ring
  have h2 : ((n : ℚ) ^ K) ^ n / (n.factorial : ℚ) =
      ∑ i ∈ range n, ((n : ℚ) ^ K) ^ (n - 1 - i) / ((n - 1 - i).factorial : ℚ) *
        ((cc K i : ℕ) : ℚ) := by
    have hkq : (n : ℚ) ^ (K * n) = ∑ i ∈ range n,
        (n.descFactorial (i + 1) : ℚ) * (cc K i : ℚ) * (n : ℚ) ^ (K * (n - 1 - i)) := by
      exact_mod_cast key K hK n hn
    rw [div_eq_iff (by positivity), ← pow_mul, hkq, sum_mul]
    apply sum_congr rfl
    intro i hi
    simp only [mem_range] at hi
    have hf : ((n - 1 - i).factorial : ℚ) * (n.descFactorial (i + 1) : ℚ) = n.factorial := by
      have := Nat.factorial_mul_descFactorial (show i + 1 ≤ n by omega)
      rw [show n - (i + 1) = n - 1 - i by omega] at this
      exact_mod_cast this
    rw [← hf, ← pow_mul]
    field_simp
  rw [h1, h2]
  ring

lemma uniq (c : ℕ → ℚ) (B B' : PowerSeries ℚ) (h0 : coeff 0 B = 1)
    (h0' : coeff 0 B' = 1)
    (h : ∀ n : ℕ, 0 < n → coeff n (expSeries (c n) * B) = 0)
    (h' : ∀ n : ℕ, 0 < n → coeff n (expSeries (c n) * B') = 0) : B = B' := by
  ext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [h0, h0']
    · have e1 := h m hm
      have e2 := h' m hm
      rw [coeff_exp_mul, sum_range_succ'] at e1 e2
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        Nat.sub_zero] at e1 e2
      have : ∑ j ∈ range m, c m ^ (j + 1) / ((j + 1).factorial : ℚ) *
          coeff (m - (j + 1)) B = ∑ j ∈ range m,
            c m ^ (j + 1) / ((j + 1).factorial : ℚ) * coeff (m - (j + 1)) B' := by
        apply sum_congr rfl
        intro j hj
        simp only [mem_range] at hj
        rw [ih (m - (j + 1)) (by omega)]
      linarith

theorem gen (K : ℕ) (hK : 1 ≤ K) :
    (∃ A : PowerSeries ℚ, constantCoeff A = 1 ∧
        ∀ n : ℕ, 0 < n → coeff n (expSeries ((n : ℚ) ^ K) * A⁻¹) = 0) ∧
      ∀ A : PowerSeries ℚ, (constantCoeff A = 1 ∧
        ∀ n : ℕ, 0 < n → coeff n (expSeries ((n : ℚ) ^ K) * A⁻¹) = 0) →
        ∀ m : ℕ, ∃ z : ℤ, coeff m A = (z : ℚ) := by
  have hc := constantCoeff_BQ K
  have hinv : ((BQ K)⁻¹)⁻¹ = BQ K := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by rw [constantCoeff_inv, hc]; simp)]
    exact PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero)
  refine ⟨⟨(BQ K)⁻¹, by rw [constantCoeff_inv, hc, inv_one], ?_⟩, ?_⟩
  · intro n hn
    rw [hinv]
    exact BQ_sol K hK n hn
  · rintro A ⟨hA0, hA⟩ m
    have hAi : A⁻¹ = BQ K := by
      apply uniq (fun n => (n : ℚ) ^ K) _ _ _ _ hA (BQ_sol K hK)
      · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hA0,
          inv_one]
      · rw [coeff_zero_eq_constantCoeff_apply, hc]
    have hAB : A * BQ K = 1 := by
      rw [← hAi]
      exact PowerSeries.mul_inv_cancel _ (by rw [hA0]; exact one_ne_zero)
    have hZ : BZ K * (BZ K).invOfUnit 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by
        rw [← coeff_zero_eq_constantCoeff_apply, BZ, coeff_mk,
          if_pos rfl, Units.val_one])
    have hM : BQ K * PowerSeries.map (Int.castRingHom ℚ) ((BZ K).invOfUnit 1) = 1 := by
      rw [← map_BZ, ← map_mul, hZ, map_one]
    have hAM : A = PowerSeries.map (Int.castRingHom ℚ) ((BZ K).invOfUnit 1) := by
      rw [← mul_one A, ← hM, ← mul_assoc, hAB, one_mul]
    refine ⟨coeff m ((BZ K).invOfUnit 1), ?_⟩
    rw [hAM, coeff_map]
    rfl


end P304322c2



/-!
# Part (ii): the coefficient of x^n in A'(x)/A(x) is L(n+1)/n!

Adapted from the completing edition oeis-a304323-c2 (3 inputs), here with 2 inputs.

Fix n states (`Fin n`). An automaton is g : states -> Fin 2 -> states. For a set I of states,
`H I` is the set of automata whose states outside I do not move and in which every state of I
can reach a state outside I. For p not in I, the automata on insert p I in which every state of I
can leave I are (H I) times a free choice of the 2 moves of p (`card_Q`); those in which p
can leave insert p I are `H (insert p I)` (`filter_Q_eq`); the others split by the set K of states
of I reached from p: the states reached from p form the strongly connected closed set
insert p K (`SC`, counted by L (K.card + 1), `SC_card`), and the rest is an element of
`H (I \ K)` (`card_fiber`). This gives the recursion `recH`. The numbers
m! [x^m] exp(n^2 x) exp(-D(x)), D(x) = sum L(j) x^j / j!, satisfy the same recursion
(`phi_succ`, from the derivative of exp(-D(x)) being -D'(x) exp(-D(x)), `dE`), so they equal
the counts (`H_eq`); at I = all states the count is 0 (`H_univ`), so exp(-D(x)) solves the
condition, it is 1 / A(x) by the uniqueness lemma `uniq` of part (i), and
A'(x)/A(x) = D'(x) (`part2`).
-/

namespace Aut322c2

open Classical


variable {α : Type} [Fintype α] [DecidableEq α]

/-- One move of the automaton g. -/
def St (g : α → Fin 2 → α) (u v : α) : Prop := ∃ i, g u i = v

/-- Reachability. -/
abbrev R (g : α → Fin 2 → α) := Relation.ReflTransGen (St g)

/-- g on C, identity moves elsewhere. -/
noncomputable def res (C : Finset α) (g : α → Fin 2 → α) : α → Fin 2 → α :=
  fun s => if s ∈ C then g s else fun _ => s

/-- Automata whose states outside I do not move. -/
noncomputable def Aut (I : Finset α) : Finset (α → Fin 2 → α) :=
  univ.filter (fun g => ∀ s, s ∉ I → g s = fun _ => s)

/-- Automata on I in which every state of I can leave I. -/
noncomputable def H (I : Finset α) : Finset (α → Fin 2 → α) :=
  (Aut I).filter (fun g => ∀ s ∈ I, ∃ t ∉ I, R g s t)

/-- Strongly connected automata on K (moves stay in K). -/
noncomputable def SC (K : Finset α) : Finset (α → Fin 2 → α) :=
  (Aut K).filter (fun g => (∀ s ∈ K, ∀ i, g s i ∈ K) ∧ ∀ s ∈ K, ∀ t ∈ K, R g s t)

lemma escape {J : Finset α} {g g' : α → Fin 2 → α} (hag : ∀ s ∈ J, g' s = g s)
    {s u : α} (h : R g s u) (hu : u ∉ J) : ∃ t ∉ J, R g' s t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨u, hu, Relation.ReflTransGen.refl⟩
  | @head a c hac _ ih =>
    obtain ⟨t, ht, hct⟩ := ih
    by_cases ha : a ∈ J
    · obtain ⟨i, hi⟩ := hac
      exact ⟨t, ht, Relation.ReflTransGen.head ⟨i, by rw [hag a ha, hi]⟩ hct⟩
    · exact ⟨a, ha, Relation.ReflTransGen.refl⟩

lemma closed_stay {C : Finset α} {g : α → Fin 2 → α} (hC : ∀ s ∈ C, ∀ i, g s i ∈ C)
    {s t : α} (hs : s ∈ C) (h : R g s t) : t ∈ C := by
  induction h with
  | refl => exact hs
  | tail _ hbc ih =>
    obtain ⟨i, rfl⟩ := hbc
    exact hC _ ih i

lemma closed_transfer {C : Finset α} {g g' : α → Fin 2 → α} (hC : ∀ s ∈ C, ∀ i, g s i ∈ C)
    (hag : ∀ s ∈ C, g' s = g s) {s t : α} (hs : s ∈ C) (h : R g s t) : R g' s t := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hsb hbc ih =>
    obtain ⟨i, rfl⟩ := hbc
    exact Relation.ReflTransGen.tail ih ⟨i, by rw [hag b (closed_stay hC hs hsb)]⟩

lemma mem_Aut {I : Finset α} {g : α → Fin 2 → α} :
    g ∈ Aut I ↔ ∀ s, s ∉ I → g s = fun _ => s := by
  simp [Aut]

lemma res_mem_Aut (C : Finset α) (g : α → Fin 2 → α) : res C g ∈ Aut C := by
  rw [mem_Aut]
  intro s hs
  simp [res, hs]

lemma res_of_mem {C : Finset α} {g : α → Fin 2 → α} {s : α} (hs : s ∈ C) :
    res C g s = g s := by
  simp [res, hs]

lemma res_of_not_mem {C : Finset α} {g : α → Fin 2 → α} {s : α} (hs : s ∉ C) :
    res C g s = fun _ => s := by
  simp [res, hs]

/-- Step a: adding a free state p. -/
lemma card_Q (I : Finset α) (p : α) (hp : p ∉ I) :
    ((Aut (insert p I)).filter (fun g => ∀ s ∈ I, ∃ t ∉ I, R g s t)).card =
      (H I).card * Fintype.card α ^ 2 := by
  have hu : Fintype.card α ^ 2 = (univ : Finset (Fin 2 → α)).card := by
    simp
  rw [hu, ← card_product]
  apply card_nbij' (fun g => (res I g, g p)) (fun hv => Function.update hv.1 p hv.2)
  · intro g hg
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Aut] at hg
    simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe, H,
      mem_filter, res_mem_Aut, true_and]
    intro s hs
    obtain ⟨t, ht, hst⟩ := hg.2 s hs
    exact escape (fun s hs => res_of_mem hs) hst ht
  · rintro ⟨h, v⟩ hhv
    simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe, H,
      mem_filter, mem_Aut] at hhv
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Aut]
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rw [mem_insert, not_or] at hs
      rw [Function.update_of_ne hs.1, hhv.1 s hs.2]
    · obtain ⟨t, ht, hst⟩ := hhv.2 s hs
      refine escape (fun s hs => ?_) hst ht
      rw [Function.update_of_ne (by rintro rfl; exact hp hs)]
  · intro g hg
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Aut] at hg
    funext s
    show Function.update (res I g) p (g p) s = g s
    by_cases hsp : s = p
    · subst hsp; simp
    · rw [Function.update_of_ne hsp]
      by_cases hs : s ∈ I
      · rw [res_of_mem hs]
      · rw [res_of_not_mem hs, hg.1 s (by simp [hsp, hs])]
  · rintro ⟨h, v⟩ hhv
    simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, and_true, mem_coe, H,
      mem_filter, mem_Aut] at hhv
    show (res I (Function.update h p v), Function.update h p v p) = (h, v)
    simp only [Function.update_self, Prod.mk.injEq, and_true]
    funext s
    by_cases hs : s ∈ I
    · rw [res_of_mem hs, Function.update_of_ne (by rintro rfl; exact hp hs)]
    · rw [res_of_not_mem hs, hhv.1 s hs]

/-- Step b: the automata of step a in which p can leave insert p I are H (insert p I). -/
lemma filter_Q_eq (I : Finset α) (p : α) :
    ((Aut (insert p I)).filter (fun g => ∀ s ∈ I, ∃ t ∉ I, R g s t)).filter
      (fun g => ∃ t ∉ insert p I, R g p t) = H (insert p I) := by
  ext g
  simp only [H, mem_filter]
  constructor
  · rintro ⟨⟨hA, hI⟩, ⟨u, hu, hpu⟩⟩
    refine ⟨hA, fun s hs => ?_⟩
    rcases mem_insert.1 hs with rfl | hs
    · exact ⟨u, hu, hpu⟩
    · obtain ⟨t, ht, hst⟩ := hI s hs
      by_cases htp : t = p
      · subst htp; exact ⟨u, hu, hst.trans hpu⟩
      · exact ⟨t, by simp [htp, ht], hst⟩
  · rintro ⟨hA, hI⟩
    refine ⟨⟨hA, fun s hs => ?_⟩, hI p (mem_insert_self p I)⟩
    obtain ⟨t, ht, hst⟩ := hI s (mem_insert_of_mem hs)
    exact ⟨t, fun h => ht (mem_insert_of_mem h), hst⟩

/-- Step d: the automata of step a in which p cannot leave insert p I and reaches exactly
K inside I, split into the strongly connected part on insert p K and the rest on I \ K. -/
lemma card_fiber (I K : Finset α) (p : α) (hp : p ∉ I) (hKI : K ⊆ I) :
    ((((Aut (insert p I)).filter (fun g => ∀ s ∈ I, ∃ t ∉ I, R g s t)).filter
      (fun g => ¬ ∃ t ∉ insert p I, R g p t)).filter
        (fun g => I.filter (R g p) = K)).card =
      (SC (insert p K)).card * (H (I \ K)).card := by
  rw [← card_product]
  set C := insert p K with hCdef
  have hCI : C ⊆ insert p I := insert_subset_insert p hKI
  apply card_nbij' (fun g => (res C g, res (I \ K) g))
    (fun gg => fun s => if s ∈ C then gg.1 s else gg.2 s)
  · intro g hg
    simp only [mem_coe, mem_filter, mem_Aut] at hg
    obtain ⟨⟨⟨hA, hI⟩, hpo⟩, hK⟩ := hg
    have F1 : ∀ t, R g p t → t ∈ insert p I := by
      intro t ht; by_contra h; exact hpo ⟨t, h, ht⟩
    have F2 : ∀ t, R g p t ↔ t ∈ C := by
      intro t
      constructor
      · intro ht
        rcases mem_insert.1 (F1 t ht) with rfl | htI
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (hK ▸ mem_filter.2 ⟨htI, ht⟩)
      · intro ht
        rcases mem_insert.1 ht with rfl | htK
        · exact Relation.ReflTransGen.refl
        · exact (mem_filter.1 (hK.symm ▸ htK : t ∈ I.filter (R g p))).2
    have F3 : ∀ s ∈ C, ∀ i, g s i ∈ C := by
      intro s hs i
      exact (F2 _).1 (((F2 s).2 hs).tail ⟨i, rfl⟩)
    have F4 : ∀ s ∈ C, R g s p := by
      intro s hs
      rcases mem_insert.1 hs with rfl | hsK
      · exact Relation.ReflTransGen.refl
      · obtain ⟨t, ht, hst⟩ := hI s (hKI hsK)
        have := F1 t (((F2 s).2 hs).trans hst)
        rcases mem_insert.1 this with rfl | htI
        · exact hst
        · exact absurd htI ht
    simp only [coe_product, Set.mem_prod, mem_coe, SC, H, mem_filter, res_mem_Aut, true_and]
    refine ⟨⟨fun s hs i => ?_, fun s hs t ht => ?_⟩, fun s hs => ?_⟩
    · rw [res_of_mem hs]; exact F3 s hs i
    · exact closed_transfer F3 (fun s hs => res_of_mem hs) hs ((F4 s hs).trans ((F2 t).2 ht))
    · obtain ⟨t, ht, hst⟩ := hI s (mem_sdiff.1 hs).1
      exact escape (fun s hs => res_of_mem hs) hst (fun h => ht (mem_sdiff.1 h).1)
  · rintro ⟨g1, g2⟩ hgg
    simp only [coe_product, Set.mem_prod, mem_coe, SC, H, mem_filter, mem_Aut] at hgg
    obtain ⟨⟨hA1, hC1, hS1⟩, hA2, hE2⟩ := hgg
    set q : α → Fin 2 → α := fun s => if s ∈ C then g1 s else g2 s with hq
    have q1 : ∀ s ∈ C, q s = g1 s := fun s hs => by simp [hq, hs]
    have hpC : p ∈ C := mem_insert_self _ _
    have notC : ∀ s ∈ I \ K, s ∉ C := by
      intro s hs hsC
      rcases mem_insert.1 hsC with rfl | hsK
      · exact hp (mem_sdiff.1 hs).1
      · exact (mem_sdiff.1 hs).2 hsK
    have q2 : ∀ s ∈ I \ K, q s = g2 s := fun s hs => by simp [hq, notC s hs]
    have qC : ∀ s ∈ C, ∀ i, q s i ∈ C := fun s hs i => by rw [q1 s hs]; exact hC1 s hs i
    have G1 : ∀ s ∈ C, ∀ t ∈ C, R q s t :=
      fun s hs t ht => closed_transfer hC1 q1 hs (hS1 s hs t ht)
    have G2 : ∀ t, R q p t → t ∈ C := fun t ht => closed_stay qC hpC ht
    show q ∈ _
    simp only [mem_coe, mem_filter, mem_Aut]
    refine ⟨⟨⟨fun s hs => ?_, fun s hs => ?_⟩, ?_⟩, ?_⟩
    · have hsC : s ∉ C := fun h => hs (hCI h)
      have hsIK : s ∉ I \ K := fun h => hs (mem_insert_of_mem (mem_sdiff.1 h).1)
      simp only [hq, hsC]
      exact hA2 s hsIK
    · by_cases hsK : s ∈ K
      · exact ⟨p, hp, G1 s (mem_insert_of_mem hsK) p hpC⟩
      · have hsIK : s ∈ I \ K := mem_sdiff.2 ⟨hs, hsK⟩
        obtain ⟨t, ht, hst⟩ := hE2 s hsIK
        obtain ⟨t', ht', hst'⟩ := escape q2 hst ht
        by_cases ht'I : t' ∈ I
        · have ht'K : t' ∈ K := by
            by_contra h; exact ht' (mem_sdiff.2 ⟨ht'I, h⟩)
          exact ⟨p, hp, hst'.trans (G1 t' (mem_insert_of_mem ht'K) p hpC)⟩
        · exact ⟨t', ht'I, hst'⟩
    · rintro ⟨t, ht, hpt⟩
      exact ht (hCI (G2 t hpt))
    · ext t
      simp only [mem_filter]
      constructor
      · rintro ⟨htI, hpt⟩
        rcases mem_insert.1 (G2 t hpt) with rfl | htK
        · exact absurd htI hp
        · exact htK
      · intro htK
        exact ⟨hKI htK, G1 p hpC t (mem_insert_of_mem htK)⟩
  · intro g hg
    simp only [mem_coe, mem_filter, mem_Aut] at hg
    obtain ⟨⟨⟨hA, _⟩, _⟩, _⟩ := hg
    funext s
    show (if s ∈ C then res C g s else res (I \ K) g s) = g s
    by_cases hsC : s ∈ C
    · rw [if_pos hsC, res_of_mem hsC]
    · rw [if_neg hsC]
      by_cases hsIK : s ∈ I \ K
      · rw [res_of_mem hsIK]
      · rw [res_of_not_mem hsIK, hA s]
        intro h
        rcases mem_insert.1 h with rfl | hsI
        · exact hsC (mem_insert_self _ _)
        · by_cases hsK : s ∈ K
          · exact hsC (mem_insert_of_mem hsK)
          · exact hsIK (mem_sdiff.2 ⟨hsI, hsK⟩)
  · rintro ⟨g1, g2⟩ hgg
    simp only [coe_product, Set.mem_prod, mem_coe, SC, H, mem_filter, mem_Aut] at hgg
    obtain ⟨⟨hA1, _, _⟩, hA2, _⟩ := hgg
    have notC : ∀ s ∈ I \ K, s ∉ C := by
      intro s hs hsC
      rcases mem_insert.1 hsC with rfl | hsK
      · exact hp (mem_sdiff.1 hs).1
      · exact (mem_sdiff.1 hs).2 hsK
    simp only [Prod.mk.injEq]
    constructor
    · funext s
      by_cases hsC : s ∈ C
      · rw [res_of_mem hsC]; simp [hsC]
      · rw [res_of_not_mem hsC, hA1 s hsC]
    · funext s
      by_cases hs : s ∈ I \ K
      · rw [res_of_mem hs]; simp [notC s hs]
      · rw [res_of_not_mem hs, hA2 s hs]

/-- The recursion for the counts H, when one state p is added to I. -/
lemma recH (I : Finset α) (p : α) (hp : p ∉ I) :
    (H I).card * Fintype.card α ^ 2 =
      (H (insert p I)).card +
        ∑ K ∈ I.powerset, (SC (insert p K)).card * (H (I \ K)).card := by
  rw [← card_Q I p hp, ← card_filter_add_card_filter_not
    (fun g => ∃ t ∉ insert p I, R g p t), filter_Q_eq]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun g => I.filter (R g p)) (t := I.powerset)]
  · apply sum_congr rfl
    intro K hK
    exact card_fiber I K p hp (mem_powerset.1 hK)
  · intro g _
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    exact filter_subset _ _

/-- Transport of reachability from an automaton on K to the one on Fin K.card. -/
lemma reach_down {K : Finset α} (e : Fin K.card ≃ K) {g : α → Fin 2 → α}
    (f : Fin 2 → Fin K.card → Fin K.card) (hf : ∀ j x, (e (f j x) : α) = g (e x) j)
    {a b : α} (h : R g a b) : ∀ x, (e x : α) = a →
      ∃ y, (e y : α) = b ∧ Relation.ReflTransGen (OMA.S_oeis_a304322_c2.Edge f) x y := by
  induction h with
  | refl => exact fun x hx => ⟨x, hx, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    intro x hx
    obtain ⟨y, hy, hxy⟩ := ih x hx
    obtain ⟨j, rfl⟩ := hbc
    exact ⟨f j y, by rw [hf, hy], hxy.tail ⟨j, rfl⟩⟩

/-- The strongly connected automata on K are counted by L (K.card). -/
lemma SC_card (K : Finset α) :
    (SC K).card = Fintype.card {f : Fin 2 → Fin K.card → Fin K.card //
      ∀ s t, Relation.ReflTransGen (OMA.S_oeis_a304322_c2.Edge f) s t} := by
  rw [Fintype.card_subtype]
  set e : Fin K.card ≃ K := K.equivFin.symm with he
  have hcl : ∀ g ∈ SC K, ∀ s ∈ K, ∀ j, g s j ∈ K := fun g hg => (mem_filter.1 hg).2.1
  refine card_bij (fun g hg => fun j x => e.symm ⟨g (e x) j, hcl g hg _ (e x).2 j⟩)
    ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and]
    intro s t
    have hst : R g (e s) (e t) := (mem_filter.1 hg).2.2 _ (e s).2 _ (e t).2
    obtain ⟨y, hy, hsy⟩ := reach_down e (fun j x => e.symm ⟨g (e x) j, hcl g hg _ (e x).2 j⟩)
      (fun j x => by rw [Equiv.apply_symm_apply]) hst s rfl
    have : y = t := e.injective (Subtype.ext hy)
    exact this ▸ hsy
  · intro g1 hg1 g2 hg2 h
    funext s j
    by_cases hs : s ∈ K
    · have := congrFun (congrFun h j) (e.symm ⟨s, hs⟩)
      simp only [Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at this
      exact this
    · rw [(mem_Aut.1 (mem_filter.1 hg1).1) s hs, (mem_Aut.1 (mem_filter.1 hg2).1) s hs]
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    let g : α → Fin 2 → α := fun s =>
      if h : s ∈ K then fun j => (e (f j (e.symm ⟨s, h⟩)) : α) else fun _ => s
    have hg1 : ∀ x j, g (e x) j = (e (f j x) : α) := by
      intro x j
      simp [g, (e x).2]
    have hgmem : g ∈ SC K := by
      simp only [SC, mem_filter, mem_Aut]
      refine ⟨fun s hs => by simp [g, hs], fun s hs j => by simp [g, hs], fun s hs t ht => ?_⟩
      have := Relation.ReflTransGen.lift (p := St g) (fun x => (e x : α))
        (fun x y hxy => by
          obtain ⟨j, rfl⟩ := hxy
          exact ⟨j, hg1 x j⟩) _ _
        (hf (e.symm ⟨s, hs⟩) (e.symm ⟨t, ht⟩))
      simpa [Function.onFun] using this
    refine ⟨g, hgmem, ?_⟩
    funext j x
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (hg1 x j)

/-- L as a Fintype count. -/
lemma L_eq (k : ℕ) : (OMA.S_oeis_a304322_c2.L k : ℚ) = (Fintype.card {f : Fin 2 → Fin k → Fin k //
      ∀ s t, Relation.ReflTransGen (OMA.S_oeis_a304322_c2.Edge f) s t} : ℚ) := by
  rw [OMA.S_oeis_a304322_c2.L, Nat.card_eq_fintype_card]

lemma H_empty : (H (∅ : Finset α)).card = 1 := by
  rw [card_eq_one]
  refine ⟨fun s _ => s, ?_⟩
  ext g
  simp only [H, Aut, mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true,
    forall_const, IsEmpty.forall_iff, implies_true, and_true, mem_singleton]
  constructor
  · intro h; funext s; exact h s
  · rintro rfl s; rfl

lemma H_univ [Nonempty α] : (H (univ : Finset α)).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro g hg
  obtain ⟨t, ht, _⟩ := (mem_filter.1 hg).2 (Classical.arbitrary α) (mem_univ _)
  exact ht (mem_univ t)

end Aut322c2

namespace Auto322c2

open PowerSeries Finset OMA.S_oeis_a304322_c2

/-- Binomial sums as products of e.g.f. coefficients. -/
lemma choose_sum (m : ℕ) (u v : ℕ → ℚ) :
    ∑ j ∈ range (m + 1), (m.choose j : ℚ) * u j * v (m - j) =
      (m.factorial : ℚ) * ∑ q ∈ antidiagonal m,
        u q.1 / (q.1.factorial : ℚ) * (v q.2 / (q.2.factorial : ℚ)) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have h := Nat.choose_mul_factorial_mul_factorial hjm
  have h' : (m.choose j : ℚ) * (j.factorial : ℚ) * ((m - j).factorial : ℚ) = m.factorial := by
    exact_mod_cast h
  rw [← h']
  field_simp

/-- e(m): m! times the coefficient of x^m in exp(-D(x)), D(x) = sum L(m) x^m / m!. -/
noncomputable def e : ℕ → ℚ
  | 0 => 1
  | m + 1 => -∑ j : Fin (m + 1), (m.choose j : ℚ) * (L (j + 1) : ℚ) * e (m - j)

lemma e_succ (m : ℕ) : e (m + 1) =
    -∑ j ∈ range (m + 1), (m.choose j : ℚ) * (L (j + 1) : ℚ) * e (m - j) := by
  rw [e, Fin.sum_univ_eq_sum_range (fun j => (m.choose j : ℚ) * (L (j + 1) : ℚ) * e (m - j))]

/-- D'(x) = sum L(j+1) x^j / j!. -/
noncomputable def Dp : PowerSeries ℚ := mk fun j => (L (j + 1) : ℚ) / (j.factorial : ℚ)

/-- exp(-D(x)). -/
noncomputable def E : PowerSeries ℚ := mk fun m => e m / (m.factorial : ℚ)

lemma coeff_deriv (F : PowerSeries ℚ) (m : ℕ) :
    coeff m (derivative ℚ F) = coeff (m + 1) F * (m + 1) := by
  rw [coeff_derivative]

lemma dE : derivative ℚ E = -(Dp * E) := by
  ext m
  rw [coeff_deriv, map_neg, coeff_mul]
  simp only [E, Dp, coeff_mk]
  rw [e_succ, choose_sum m (fun j => (L (j + 1) : ℚ)) e, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma dExp (c : ℚ) : derivative ℚ (expSeries c) = C c * expSeries c := by
  ext m
  rw [coeff_deriv, coeff_C_mul]
  simp only [expSeries, coeff_mk, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-- phi(m) = m! [x^m] exp(c x) exp(-D(x)) satisfies the recursion of the counts H. -/
lemma phi_succ (c : ℚ) (m : ℕ) :
    ((m + 1).factorial : ℚ) * coeff (m + 1) (expSeries c * E) =
      c * ((m.factorial : ℚ) * coeff m (expSeries c * E)) -
        ∑ j ∈ range (m + 1), (m.choose j : ℚ) * (L (j + 1) : ℚ) *
          (((m - j).factorial : ℚ) * coeff (m - j) (expSeries c * E)) := by
  have hd : derivative ℚ (expSeries c * E) = C c * (expSeries c * E) - Dp * (expSeries c * E) := by
    rw [Derivation.leibniz, dE, dExp, smul_eq_mul, smul_eq_mul]
    ring
  have h := congrArg (coeff m) hd
  rw [coeff_deriv, map_sub, coeff_C_mul, coeff_mul m Dp (expSeries c * E)] at h
  rw [choose_sum m (fun j => (L (j + 1) : ℚ))
    (fun i => (i.factorial : ℚ) * coeff i (expSeries c * E))]
  have hs : ∑ q ∈ antidiagonal m, (L (q.1 + 1) : ℚ) / (q.1.factorial : ℚ) *
      ((q.2.factorial : ℚ) * coeff q.2 (expSeries c * E) / (q.2.factorial : ℚ)) =
      ∑ q ∈ antidiagonal m, coeff q.1 Dp * coeff q.2 (expSeries c * E) := by
    apply sum_congr rfl
    intro q _
    simp only [Dp, coeff_mk]
    have : (q.2.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have h2 : ∑ q ∈ antidiagonal m, coeff q.1 Dp * coeff q.2 (expSeries c * E) =
      c * coeff m (expSeries c * E) - coeff (m + 1) (expSeries c * E) * (m + 1) := by
    linarith
  rw [hs, h2, Nat.factorial_succ]
  push_cast
  ring

/-- The count of automata on I whose states can all leave I is phi(|I|), with c = n^2. -/
lemma H_eq (n : ℕ) (I : Finset (Fin n)) :
    ((Aut322c2.H I).card : ℚ) =
      (I.card.factorial : ℚ) * coeff I.card (expSeries ((n : ℚ) ^ 2) * E) := by
  induction I using Finset.strongInduction with
  | H I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · rw [Aut322c2.H_empty]
      simp [coeff_mul, expSeries, E, e]
    · have hI : I = insert p (I.erase p) := (insert_erase hp).symm
      have hpI : p ∉ I.erase p := notMem_erase p I
      have hrec := Aut322c2.recH (I.erase p) p hpI
      rw [← hI] at hrec
      have hrecQ : ((Aut322c2.H I).card : ℚ) =
          ((Aut322c2.H (I.erase p)).card : ℚ) * (n : ℚ) ^ 2 -
            ∑ K ∈ (I.erase p).powerset, ((Aut322c2.SC (insert p K)).card : ℚ) *
              ((Aut322c2.H (I.erase p \ K)).card : ℚ) := by
        have := congrArg (fun x : ℕ => (x : ℚ)) hrec
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow,
          Fintype.card_fin] at this
        linarith
      have hsum : ∑ K ∈ (I.erase p).powerset, ((Aut322c2.SC (insert p K)).card : ℚ) *
          ((Aut322c2.H (I.erase p \ K)).card : ℚ) =
          ∑ K ∈ (I.erase p).powerset, (fun k : ℕ => (L (k + 1) : ℚ) *
            ((((I.erase p).card - k).factorial : ℚ) *
              coeff ((I.erase p).card - k) (expSeries ((n : ℚ) ^ 2) * E))) K.card := by
        apply sum_congr rfl
        intro K hK
        have hKs : K ⊆ I.erase p := mem_powerset.1 hK
        have hpK : p ∉ K := fun h => hpI (hKs h)
        rw [Aut322c2.SC_card, card_insert_of_notMem hpK, ← Aut322c2.L_eq,
          ih _ (Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hp)),
          card_sdiff_of_subset hKs]
      have hpc := Finset.sum_powerset_apply_card (fun k : ℕ => (L (k + 1) : ℚ) *
            ((((I.erase p).card - k).factorial : ℚ) *
              coeff ((I.erase p).card - k) (expSeries ((n : ℚ) ^ 2) * E))) (x := I.erase p)
      rw [hrecQ, hsum, hpc, ih _ (erase_ssubset hp)]
      have hc : I.card = (I.erase p).card + 1 := (card_erase_add_one hp).symm
      rw [hc, phi_succ]
      simp only [nsmul_eq_mul]
      rw [mul_comm _ ((n : ℚ) ^ 2)]
      congr 1
      apply sum_congr rfl
      intro j _
      ring

lemma E_sol (n : ℕ) (hn : 0 < n) : coeff n (expSeries ((n : ℚ) ^ 2) * E) = 0 := by
  have h := H_eq n (univ : Finset (Fin n))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Aut322c2.H_univ, card_univ, Fintype.card_fin] at h
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  exact (mul_eq_zero.1 h.symm).resolve_left this

lemma constE : constantCoeff E = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [E, e]

theorem part2 : ∀ A : PowerSeries ℚ, IsSol A → ∀ n : ℕ,
      coeff n (derivative ℚ A * A⁻¹) = c (n + 1) := by
  intro A hA n
  have hAi : A⁻¹ = E := by
    apply P304322c2.uniq (fun n => (n : ℚ) ^ 2) _ _ _ _ hA.2 E_sol
    · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, hA.1, inv_one]
    · rw [coeff_zero_eq_constantCoeff_apply, constE]
  have hAE : A * E = 1 := by
    rw [← hAi]
    exact PowerSeries.mul_inv_cancel _ (by rw [hA.1]; exact one_ne_zero)
  have hd := congrArg (derivative ℚ) hAE
  rw [Derivation.leibniz, dE, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at hd
  have hkey : derivative ℚ A * A⁻¹ = Dp := by
    rw [hAi]
    calc derivative ℚ A * E = Dp * (A * E) := by linear_combination hd
      _ = Dp := by rw [hAE, mul_one]
  rw [hkey, Dp, coeff_mk, c, Nat.add_sub_cancel]

end Auto322c2

theorem OMA.solution : type_of% @OMA.S_oeis_a304322_c2.main :=
  ⟨P304322c2.gen 2 (by norm_num), Auto322c2.part2⟩
