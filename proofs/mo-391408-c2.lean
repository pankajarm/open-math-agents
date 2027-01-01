import OMAStatements.S_mo_391408_c2
import Mathlib

namespace OffDiagMoebius
open OMA.S_mo_391408_c2
open scoped ArithmeticFunction.Moebius

private lemma card_le (N q a : ℕ) (hq : 0 < q) : (progression N q a).card ≤ N / q + 1 := by
  have h : Set.InjOn (· / q) (progression N q a) := by
    intro x hx y hy hxy
    simp only [progression, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hx hy
    have := Nat.div_add_mod x q
    have := Nat.div_add_mod y q
    simp only at hxy
    rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, hxy, hx.2, hy.2]
  have := Finset.card_le_card_of_injOn (· / q) (t := Finset.range (N / q + 1)) (fun x hx => by
    rw [progression, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.2)) h
  simpa using this

private lemma sym (S : Finset ℕ) (f : ℕ → ℕ → ℤ) (hf : ∀ a b, f a b = f b a) :
    ∑ n ∈ S, ∑ m ∈ S.erase n, f n m = 2 * ∑ n ∈ S, ∑ m ∈ S.filter (n < ·), f n m := by
  have h1 : ∀ n, ∑ m ∈ S.erase n, f n m =
      ∑ m ∈ S, ((if n < m then f n m else 0) + (if m < n then f n m else 0)) := by
    intro n
    rw [← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases lt_trichotomy n m with h | rfl | h
    · simp [h, h.ne', h.not_gt]
    · simp
    · simp [h, h.ne, h.not_gt]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun n m => if m < n then f n m else 0)]
  simp only [Finset.sum_filter, two_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [hf]

private lemma vanish (N q a d : ℕ) (hd : 2 ≤ d) (hq : d ^ 2 ∣ q) (ha : d ^ 2 ∣ a) :
    ∀ n ∈ progression N q a, μ n = 0 := by
  intro n hn
  simp only [progression, Finset.mem_filter] at hn
  have h1 : d ^ 2 ∣ a % q := (Nat.dvd_mod_iff hq).2 ha
  have h2 : d ^ 2 ∣ n := by
    rw [← hn.2] at h1
    exact (Nat.dvd_mod_iff hq).1 h1
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hs
  have := hs d (by rw [← pow_two]; exact h2)
  rw [Nat.isUnit_iff] at this
  omega

end OffDiagMoebius

open OffDiagMoebius OMA.S_mo_391408_c2 in
open scoped ArithmeticFunction.Moebius in
theorem OMA.solution : type_of% @OMA.S_mo_391408_c2.main := by
  intro N q a hq
  set S := progression N q a with hS
  have hsym := sym S (fun n m => μ n * μ m) (fun a b => mul_comm _ _)
  have hc := card_le N q a hq
  -- offDiagonal = M² - #sf, with |M| ≤ #sf ≤ #S
  have hsq : ∀ n, (μ n : ℤ) * μ n = if Squarefree n then 1 else 0 := by
    intro n
    split_ifs with h
    · rcases ArithmeticFunction.moebius_apply_of_squarefree h ▸ neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n)
        with h' | h' <;> rw [h'] <;> norm_num
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
  have hid : offDiagonal S = (∑ n ∈ S, (μ n : ℤ)) ^ 2 - ((S.filter Squarefree).card : ℤ) := by
    rw [offDiagonal, pow_two, Finset.sum_mul_sum]
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.add_sum_erase S _ hn, hsq]
    simp
  have hM : |∑ n ∈ S, (μ n : ℤ)| ≤ ((S.filter Squarefree).card : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun n _ => ?_
    have := hsq n
    split_ifs at this ⊢ with h
    · rw [← abs_mul_self, abs_mul] at this; nlinarith [abs_nonneg (μ n)]
    · rw [mul_self_eq_zero.1 this, abs_zero]
  have hf : ((S.filter Squarefree).card : ℤ) ≤ ((N / q + 1 : ℕ) : ℤ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans hc
  have hf0 : (0 : ℤ) ≤ ((S.filter Squarefree).card : ℤ) := by positivity
  have hM2 : (∑ n ∈ S, (μ n : ℤ)) ^ 2 ≤ ((S.filter Squarefree).card : ℤ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hM 2
  refine ⟨fun d hd h1 h2 => ?_, hsym, ?_, ?_⟩
  · rw [offDiagonal]
    refine Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun m _ => ?_
    rw [vanish N q a d hd h1 h2 n hn]; simp
  · rw [hid]; nlinarith [sq_nonneg (∑ n ∈ S, (μ n : ℤ))]
  · rw [hid]; nlinarith
