import OMAStatements.S_mo_470495
import Mathlib

namespace OMA.W204

open scoped ENNReal

noncomputable def u (t : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((n : ℝ) ^ t)⁻¹)

lemma u_mul {t : ℝ} (a b : ℕ) : u t (a * b) = u t a * u t b := by
  unfold u
  rw [← ENNReal.ofReal_mul (by positivity), Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_inv]

lemma u_zero {t : ℝ} (ht : 0 < t) : u t 0 = 0 := by
  simp [u, Real.zero_rpow ht.ne']

lemma u_pow (t : ℝ) (p N : ℕ) : u t (p ^ N) = ENNReal.ofReal ((((p : ℝ) ^ t)⁻¹) ^ N) := by
  unfold u
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg _), inv_pow]

lemma zetaZ {t : ℝ} (ht : 1 < t) :
    ENNReal.ofReal (riemannZeta (t : ℂ)).re = ∑' n, u t n := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using ht)]
  have : ∀ n : ℕ, 1 / (n : ℂ) ^ (t : ℂ) = ((((n : ℝ) ^ t)⁻¹ : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _), one_div]
    simp
  simp_rw [this]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  exact ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (Real.summable_nat_rpow_inv.mpr ht)

lemma zeta_ne_top {t : ℝ} (ht : 1 < t) : ∑' n, u t n ≠ ⊤ := by
  rw [← zetaZ ht]
  exact ENNReal.ofReal_ne_top

lemma logZeta {t : ℝ} (ht : 1 < t) :
    Real.log (riemannZeta (t : ℂ)).re = ∑' p : Nat.Primes, -Real.log (1 - ((p : ℝ) ^ t)⁻¹) := by
  have h := riemannZeta_eulerProduct_exp_log (s := (t : ℂ)) (by simpa using ht)
  have : ∀ p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(t : ℂ))) =
      ((-Real.log (1 - ((p : ℝ) ^ t)⁻¹) : ℝ) : ℂ) := by
    intro p
    have hp1 : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
    have hlt : ((p : ℝ) ^ t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 (by linarith))
    rw [Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.cpow_neg]
    simp
  simp_rw [this] at h
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp] at h
  rw [← h, Complex.ofReal_re, Real.log_exp]


lemma logSeries {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ENNReal.ofReal (-Real.log (1 - x)) = ∑' m : ℕ, ENNReal.ofReal (x ^ (m + 1) / (m + 1)) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  rw [← hs.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable

lemma divSum (j : ℕ) :
    ∑' k : ℕ, (if k + 1 ∣ j + 1 then ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((j : ℝ) + 1)) else 0)
      = 1 := by
  rw [tsum_eq_sum (s := Finset.range (j + 1))]
  · have e : ∀ k ∈ Finset.range (j + 1),
        (if k + 1 ∣ j + 1 then ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((j : ℝ) + 1)) else 0) =
        ENNReal.ofReal ((if k + 1 ∣ j + 1 then (Nat.totient (k + 1) : ℝ) else 0) / ((j : ℝ) + 1)) := by
      intro k _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
      ← Finset.sum_div]
    have h := Nat.sum_totient' (j + 1)
    rw [Finset.sum_filter, Finset.sum_range_succ'] at h
    simp only [Nat.totient_zero, ite_self, add_zero] at h
    have h' : (∑ k ∈ Finset.range (j + 1), (if k + 1 ∣ j + 1 then (Nat.totient (k + 1) : ℝ) else 0))
        = (j : ℝ) + 1 := by
      have := congrArg (fun z : ℕ => (z : ℝ)) h
      push_cast [Nat.cast_sum, Nat.cast_ite] at this
      exact this
    rw [h', div_self (by positivity), ENNReal.ofReal_one]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [if_neg]
    intro hd
    have := Nat.le_of_dvd (Nat.succ_pos _) hd
    omega

lemma inner (k j : ℕ) :
    ∑' m : ℕ, (if (k + 1) * (m + 1) = j + 1 then
      ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (((k : ℝ) + 1) * ((m : ℝ) + 1))) else 0) =
    if k + 1 ∣ j + 1 then ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / ((j : ℝ) + 1)) else 0 := by
  by_cases hd : k + 1 ∣ j + 1
  · obtain ⟨q, hq⟩ := hd
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by
      rcases q with _ | q
      · simp at hq
      · simp⟩
    rw [if_pos ⟨q' + 1, hq⟩, tsum_eq_single q']
    · rw [if_pos hq.symm]
      have : ((k : ℝ) + 1) * ((q' : ℝ) + 1) = (j : ℝ) + 1 := by
        have := congrArg (fun z : ℕ => (z : ℝ)) hq
        push_cast at this
        linarith
      rw [this]
    · intro m hm
      rw [if_neg]
      intro h
      rw [hq] at h
      exact hm (by
        have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h
        omega)
  · rw [if_neg hd]
    apply ENNReal.tsum_eq_zero.mpr
    intro m
    rw [if_neg]
    intro h
    exact hd ⟨m + 1, h.symm⟩

lemma reindex (g : ℕ → ℝ≥0∞) :
    ∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (((k : ℝ) + 1) * ((m : ℝ) + 1)))
      * g ((k + 1) * (m + 1)) = ∑' j : ℕ, g (j + 1) := by
  have e1 : ∀ k m : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (((k : ℝ) + 1) * ((m : ℝ) + 1)))
      * g ((k + 1) * (m + 1)) = ∑' j : ℕ, (if (k + 1) * (m + 1) = j + 1 then
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (((k : ℝ) + 1) * ((m : ℝ) + 1))) else 0)
          * g (j + 1) := by
    intro k m
    rw [tsum_eq_single ((k + 1) * (m + 1) - 1)]
    · have hpos : 1 ≤ (k + 1) * (m + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [if_pos (by omega), Nat.sub_add_cancel hpos]
    · intro j hj
      rw [if_neg (by omega), zero_mul]
  simp_rw [e1]
  rw [tsum_congr (fun k => ENNReal.tsum_comm), ENNReal.tsum_comm]
  refine tsum_congr (fun j => ?_)
  simp_rw [ENNReal.tsum_mul_right]
  rw [tsum_congr (fun k => inner k j), divSum, one_mul]


lemma omegaSum {n : ℕ} (hn : n ≠ 0) :
    ((ArithmeticFunction.cardFactors n : ℕ) : ℝ≥0∞) =
      ∑' p : Nat.Primes, ∑' m : ℕ, (if (p : ℕ) ^ (m + 1) ∣ n then 1 else 0) := by
  have h1 : ∀ p : Nat.Primes, ∑' m : ℕ, (if (p : ℕ) ^ (m + 1) ∣ n then (1 : ℝ≥0∞) else 0) =
      (n.factorization p : ℝ≥0∞) := by
    intro p
    rw [tsum_eq_sum (s := Finset.range (n.factorization p))]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [if_pos ((p.prop.pow_dvd_iff_le_factorization hn).mpr (by omega))]
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      rw [if_neg]
      rw [p.prop.pow_dvd_iff_le_factorization hn]
      omega
  rw [tsum_congr h1]
  have h2 : ∑' p : Nat.Primes, (n.factorization p : ℝ≥0∞) =
      ∑' p : ℕ, (n.factorization p : ℝ≥0∞) := by
    have hsupp : Function.support (fun p : ℕ => (n.factorization p : ℝ≥0∞)) ⊆ {p : ℕ | p.Prime} := by
      intro p hp
      rw [Function.mem_support] at hp
      have : n.factorization p ≠ 0 := by
        intro h
        exact hp (by simp [h])
      exact Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr this)
    exact tsum_subtype_eq_of_support_subset (f := fun p : ℕ => (n.factorization p : ℝ≥0∞)) hsupp
  rw [h2, tsum_eq_sum (s := n.factorization.support)]
  · rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.cast_sum]
  · intro p hp
    rw [Finsupp.notMem_support_iff] at hp
    simp [hp]

lemma dvdSum {t : ℝ} {d : ℕ} (hd : d ≠ 0) :
    ∑' n : ℕ, (if d ∣ n then u t n else 0) = u t d * ∑' n : ℕ, u t n := by
  rw [← ENNReal.tsum_mul_left]
  simp_rw [← u_mul]
  rw [← Function.Injective.tsum_eq (g := fun j : ℕ => d * j) (mul_right_injective₀ hd)]
  · apply tsum_congr
    intro j
    rw [if_pos (dvd_mul_right d j)]
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases h : d ∣ n
    · obtain ⟨j, rfl⟩ := h
      exact ⟨j, rfl⟩
    · exact absurd (if_neg h) hn

lemma primePowLe (t : ℝ) :
    ∑' p : Nat.Primes, ∑' m : ℕ, u t ((p : ℕ) ^ (m + 1)) ≤ ∑' n : ℕ, u t n := by
  rw [← ENNReal.tsum_prod (f := fun (p : Nat.Primes) (m : ℕ) => u t ((p : ℕ) ^ (m + 1)))]
  apply ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 1))
  rintro ⟨p, m⟩ ⟨q, l⟩ h
  simp only at h
  have hpq : (p : ℕ) = q := by
    have hd : (p : ℕ) ∣ (q : ℕ) ^ (l + 1) := by
      rw [← h]
      exact dvd_pow_self _ (Nat.succ_ne_zero m)
    exact (Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (p.prop.dvd_of_dvd_pow hd)
  rw [hpq] at h
  have := Nat.pow_right_injective q.prop.two_le h
  simp only [Nat.add_right_cancel_iff] at this
  rw [Prod.mk.injEq]
  exact ⟨Subtype.ext hpq, this⟩

lemma logZetaENN {t : ℝ} (ht : 1 < t) :
    ENNReal.ofReal (Real.log (riemannZeta (t : ℂ)).re) =
      ∑' p : Nat.Primes, ∑' m : ℕ,
        ENNReal.ofReal ((((p : ℝ) ^ t)⁻¹) ^ (m + 1) / (m + 1)) := by
  have hx : ∀ p : Nat.Primes, 0 ≤ ((p : ℝ) ^ t)⁻¹ ∧ ((p : ℝ) ^ t)⁻¹ < 1 := by
    intro p
    have hp1 : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 (by linarith))⟩
  have he : ∀ p : Nat.Primes, ENNReal.ofReal (-Real.log (1 - ((p : ℝ) ^ t)⁻¹)) =
      ∑' m : ℕ, ENNReal.ofReal ((((p : ℝ) ^ t)⁻¹) ^ (m + 1) / (m + 1)) :=
    fun p => logSeries (hx p).1 (hx p).2
  have hnn : ∀ p : Nat.Primes, 0 ≤ -Real.log (1 - ((p : ℝ) ^ t)⁻¹) := by
    intro p
    have := Real.log_nonpos (by linarith [(hx p).2]) (by linarith [(hx p).1] : 1 - ((p : ℝ) ^ t)⁻¹ ≤ 1)
    linarith
  have hfin : ∑' p : Nat.Primes, ENNReal.ofReal (-Real.log (1 - ((p : ℝ) ^ t)⁻¹)) ≠ ⊤ := by
    rw [tsum_congr he]
    apply ne_top_of_le_ne_top (zeta_ne_top ht)
    refine le_trans ?_ (primePowLe t)
    apply ENNReal.tsum_le_tsum
    intro p
    apply ENNReal.tsum_le_tsum
    intro m
    rw [u_pow]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_self (by positivity [(hx p).1])
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hsum : Summable (fun p : Nat.Primes => -Real.log (1 - ((p : ℝ) ^ t)⁻¹)) := by
    have := ENNReal.summable_toReal hfin
    simpa [ENNReal.toReal_ofReal (hnn _)] using this
  rw [logZeta ht, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact tsum_congr he

end OMA.W204

open OMA.W204 in
theorem OMA.solution : type_of% @OMA.S_mo_470495.main := by
  intro s hs
  have hs0 : 0 < s := by linarith
  have hL : (∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ) ^ s)) =
      (∑' p : Nat.Primes, ∑' m : ℕ, u s ((p : ℕ) ^ (m + 1))) * ∑' n : ℕ, u s n := by
    have hterm : ∀ n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ) ^ s) =
        ∑' p : Nat.Primes, ∑' m : ℕ, (if (p : ℕ) ^ (m + 1) ∣ n then u s n else 0) := by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp [u_zero hs0]
      · rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          omegaSum hn, ← ENNReal.tsum_mul_right]
        refine tsum_congr (fun p => ?_)
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr (fun m => ?_)
        split_ifs <;> simp [u]
    rw [tsum_congr hterm, ENNReal.tsum_comm]
    rw [tsum_congr (fun p => ENNReal.tsum_comm)]
    have : ∀ p : Nat.Primes, ∑' m : ℕ, ∑' n : ℕ, (if (p : ℕ) ^ (m + 1) ∣ n then u s n else 0) =
        ∑' m : ℕ, u s ((p : ℕ) ^ (m + 1)) * ∑' n : ℕ, u s n :=
      fun p => tsum_congr (fun m => dvdSum (pow_ne_zero _ p.prop.ne_zero))
    rw [tsum_congr this]
    simp_rw [ENNReal.tsum_mul_right]
  have hR : ∀ k : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1) *
      Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re) =
      ∑' p : Nat.Primes, ∑' m : ℕ,
        ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (((k : ℝ) + 1) * ((m : ℝ) + 1))) *
          u s ((p : ℕ) ^ ((k + 1) * (m + 1))) := by
    intro k
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have ht : 1 < s * ((k : ℝ) + 1) := by nlinarith
    rw [ENNReal.ofReal_mul (by positivity), logZetaENN ht, ← ENNReal.tsum_mul_left]
    refine tsum_congr (fun p => ?_)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    rw [← ENNReal.ofReal_mul (by positivity), u_pow, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e : ((p : ℝ) ^ (s * ((k : ℝ) + 1)))⁻¹ = (((p : ℝ) ^ s)⁻¹) ^ (k + 1) := by
      rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul_natCast (Nat.cast_nonneg _), inv_pow]
    rw [e, ← pow_mul]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    field_simp
  have hRsum : (∑' k : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1) *
      Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)) =
      ∑' p : Nat.Primes, ∑' m : ℕ, u s ((p : ℕ) ^ (m + 1)) := by
    rw [tsum_congr hR, ENNReal.tsum_comm]
    refine tsum_congr (fun p => ?_)
    exact reindex (fun N => u s ((p : ℕ) ^ N))
  rw [hL, hRsum, zetaZ hs]
  refine ⟨mul_comm _ _, ENNReal.mul_ne_top
    (ne_top_of_le_ne_top (zeta_ne_top hs) (primePowLe s)) (zeta_ne_top hs)⟩
