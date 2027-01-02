import OMAStatements.S_oeis_a258903_c2
import Mathlib

-- Part (i) is the proof of the former edition on upstream main (proofs/oeis-a258903.lean),
-- copied with its comments, with only the namespace changed (solution credited to kofls, PR 23145).
-- Parts (ii) and (iii) are new.

namespace A258903c2

open OMA.S_oeis_a258903_c2 Nat Finset

-- Power periodicity as in A052895. Only the two endpoint divisors survive.
lemma R : ∀ n k d, k ≤ n → φ k ∣ d → ∀ a, a ^ (n + d) ≡ a ^ n [MOD k]
  | 0, _, _, _, _, _ => by simp_all
  | n + 1, k, _, _, ⟨t, rfl⟩, a => by
    by_cases h : a.Coprime k
    simpa [pow_add, pow_mul] using ((ModEq.pow_totient h).pow t).mul_left _
    obtain ⟨p, q, ⟨b, e⟩, c, rfl⟩ := Prime.not_coprime_iff_dvd.1 h
    have := ((R n c _ (by nlinarith [q.two_le])
      ((totient_dvd_of_dvd ⟨p, mul_comm ..⟩).mul_right t) a).mul_left b).mul_left' p
    grind

theorem partI : ∀ M : ℕ, 0 < M → ∃ N : ℕ, ∀ n ≥ N,
    seq 2 3 (n + M.totient) ≡ seq 2 3 n [MOD M] := by
  intro k u
  have f (n d e : ℕ) (hn : 2*k+4 ≤ n) (h : d*e = n) (hd : d ≠ 1) (he : e ≠ 1) :
      d ! * e ! * k ∣ n ! := by
    have g : d+e+k ≤ n := by
      have ⟨_,_⟩ := mul_ne_zero_iff.mp (show d*e ≠ 0 by lia)
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by lia)
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ e by lia)
      nlinarith
    exact (Nat.mul_dvd_mul (factorial_mul_factorial_dvd_factorial_add d e)
      (dvd_factorial u le_rfl)).trans ((factorial_mul_factorial_dvd_factorial_add _ _).trans
      (factorial_dvd_factorial g))
  refine ⟨2*k+4,fun n hn => ?_⟩
  have g (m : ℕ) (hm : 2*k+4 ≤ m) : seq 2 3 m ≡ 2*3^m+2^m*3 [MOD k] := by
    have h : m ≠ 0 := by lia
    rw [← ZMod.natCast_eq_natCast_iff,seq,if_neg h]
    push_cast
    have sub : ({(1,m),(m,1)} : Finset (ℕ × ℕ)) ⊆ m.divisorsAntidiagonal := by
      simp [insert_subset_iff,mem_divisorsAntidiagonal,h]
    rw [← sum_subset sub]
    · rw [sum_pair (by simp;lia : (1,m) ≠ (m,1))]
      simp [term, Nat.mul_div_cancel _ (factorial_pos _)]
    rintro ⟨d,e⟩ hd hx
    have g := (mem_divisorsAntidiagonal.mp hd).1
    simp at hx g
    have t := (f _ d e hm g (by grind) (by grind)).trans (dvd_mul_left _ (2^d*3^e))
    exact (ZMod.natCast_eq_zero_iff _ _).2
      ((Nat.dvd_div_iff_mul_dvd ((dvd_mul_right _ _).trans t)).2 t)
  have t := R n k _ (by lia) dvd_rfl
  exact (g _ (by lia)).trans ((((t 3).mul_left 2).add ((t 2).mul_right 3)).trans (g n hn).symm)

open PowerSeries
open scoped PowerSeries.WithPiTopology

lemma coeff_summand (m k : ℕ) : coeff k (summand m) =
    (2 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ) *
      (if (m + 1) ∣ k then (3 : ℝ) ^ (k / (m + 1)) / ((k / (m + 1))! : ℝ) else 0) := by
  rw [summand, coeff_C_mul, coeff_subst_X_pow (by omega)]
  split_ifs <;> simp [coeff_rescale, coeff_exp, div_eq_mul_inv]

lemma hexp2 : HasSum (fun m : ℕ => (2 : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)) (Real.exp 2 - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (2 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  have := (hasSum_nat_add_iff' 1).mpr h
  simpa using this

lemma hcoeff (k : ℕ) : HasSum (fun m => coeff k (summand m))
    (if k = 0 then Real.exp 2 - 1 else
      ∑ d ∈ k.divisors, (2 : ℝ) ^ d / (d ! : ℝ) * ((3 : ℝ) ^ (k / d) / ((k / d)! : ℝ))) := by
  split_ifs with hk
  · subst hk; simpa [coeff_summand] using hexp2
  · have hs : ∀ m ∉ (k.divisors.image (fun d => d - 1)), coeff k (summand m) = 0 := by
      intro m hm
      rw [coeff_summand, if_neg, mul_zero]
      intro hd; apply hm; rw [mem_image]
      exact ⟨m + 1, by simp [hd, hk], by simp⟩
    have e : ∑ d ∈ k.divisors, (2 : ℝ) ^ d / (d ! : ℝ) * ((3 : ℝ) ^ (k / d) / ((k / d)! : ℝ)) =
        ∑ m ∈ k.divisors.image (fun d => d - 1), coeff k (summand m) := by
      rw [sum_image (fun a ha b hb h => by
        have := Nat.pos_of_mem_divisors (mem_coe.mp ha)
        have := Nat.pos_of_mem_divisors (mem_coe.mp hb); have h' : a - 1 = b - 1 := h; omega)]
      refine sum_congr rfl fun d hd => ?_
      have hd1 : d - 1 + 1 = d := by have := Nat.pos_of_mem_divisors hd; omega
      rw [coeff_summand, hd1, if_pos (Nat.dvd_of_mem_divisors hd)]
    rw [e]; exact hasSum_sum_of_ne_finset_zero hs

lemma summable_summand : Summable summand := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]; exact fun k => (hcoeff k).summable

lemma fact_dvd (d e : ℕ) (h : d * e ≠ 0) : d ! * e ! ∣ (d * e)! := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · obtain rfl : d = 1 := by have := mul_ne_zero_iff.mp h; omega
    simp
  rcases Nat.lt_or_ge e 2 with he | he
  · obtain rfl : e = 1 := by have := mul_ne_zero_iff.mp h; omega
    simp
  exact (factorial_mul_factorial_dvd_factorial_add d e).trans
    (factorial_dvd_factorial (by nlinarith))

lemma coeff_egf (n : ℕ) : (n ! : ℝ) * coeff n egf = seq 2 3 n := by
  have hts := (summable_summand.hasSum)
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hts
  have e1 : coeff n (∑' m, summand m) = _ := ((hts n).unique (hcoeff n))
  rw [egf, map_add, e1, coeff_C, seq]
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  rw [if_neg hn, if_neg hn, if_neg hn, zero_add, mul_sum]
  rw [Nat.sum_divisorsAntidiagonal (fun d e => term 2 3 n (d, e)), Nat.cast_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at he; exact hn he
  have hde : n / d = e := by rw [he, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
  rw [hde, term]
  simp only
  rw [Nat.cast_div ((fact_dvd d e (he ▸ hn)).trans (he ▸ dvd_mul_left _ _)) (by positivity)]
  push_cast
  field_simp

lemma partIII : ∀ M : ℕ, 0 < M → ∃ N : ℕ, ∀ n ≥ N, ∃ q : ℤ,
    a (n + M.totient) - a n = (M : ℝ) * q := by
  intro M hM
  obtain ⟨N, hN⟩ := partI M hM
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨q, hq⟩ := (hN n hn).symm.dvd
  refine ⟨q, ?_⟩
  rw [a, a, coeff_egf, coeff_egf]
  have := congrArg (fun z : ℤ => (z : ℝ)) hq
  push_cast at this
  linarith

end A258903c2

theorem OMA.solution : type_of% @OMA.S_oeis_a258903_c2.main :=
  ⟨A258903c2.partI, ⟨A258903c2.summable_summand, A258903c2.coeff_egf⟩, A258903c2.partIII⟩
