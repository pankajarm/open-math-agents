import OMAStatements.S_oeis_a056826_c2
import Mathlib

-- Proof of the A056826 edition (oeis-a056826-c2).
-- Part (i), the negation of Ordowski's conjecture: the counterexample at b(9), the Lucas-Pratt
-- certificates and the divisor certificate are reused, with renamed namespaces, from @osvo's
-- merged proof of oeis-a056826 (PR #337391), which credits its Lucas-Pratt data and certificate
-- argument to @wtho704. Parts (ii) and (iii) (T. D. Noe's comment) are new here.
-- (parent proof header) Credit: @osvo
/-!
# A counterexample to Ordowski's primality conjecture

At p = b(9), the quotient has the proper divisor q = 4 * 17726798566 * p + 1.
The modular computation below takes place modulo (p+1)*q, so divisibility
holds after division by p+1 without any cancellation assumption on q.

The same conjecture is also registered with a(1) = 1 as A394410.
This file adapts our PR #337333 to the original zero-based recurrence.
-- Source: https://github.com/osvo/open-math-agents/blob/e67905bf2e18e5a5f34345e0ca2d4220c554ec10/proofs/oeis-a394410.lean

The Lucas-Pratt data for p and the certificate argument are due to @wtho704
in LeftToSolve team note 88491 and reduction PR #20146.
-/

namespace A056826c2Proof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3d8c7f42b967605b6dc2b313747d49086976889/reductions/oeis-a394410.R1.lean#L126-L142 (via LTS Wiki)
private lemma ord_certify {p : ℕ} (g : ZMod p) (factors : List ℕ)
    (hprod : p - 1 = factors.prod)
    (hfull : g ^ (p - 1) = 1)
    (hfactors : ∀ r ∈ factors, Nat.Prime r ∧ g ^ ((p - 1) / r) ≠ 1) :
    Nat.Prime p := by
  apply lucas_primality p g hfull
  intro q hq hdvd
  rw [hprod] at hdvd
  have contains (xs : List ℕ) (hs : ∀ r ∈ xs, Nat.Prime r)
      (hd : q ∣ xs.prod) : q ∈ xs := by
    induction xs with
    | nil => exact (hq.not_dvd_one hd).elim
    | cons r rs ih =>
      rcases hq.dvd_mul.mp hd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hs r (by simp))).mp h))
      · exact List.mem_cons.mpr (Or.inr (ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) h))
  exact (hfactors q (contains factors (fun r hr => (hfactors r hr).1) hdvd)).2


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3d8c7f42b967605b6dc2b313747d49086976889/reductions/oeis-a394410.R1.lean#L205-L368 (via LTS Wiki)
private lemma ord_prime_22921 : Nat.Prime 22921 := by
  apply ord_certify (7 : ZMod 22921) [2, 2, 2, 3, 5, 191] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_1558409 : Nat.Prime 1558409 := by
  apply ord_certify (3 : ZMod 1558409) [2, 2, 2, 83, 2347] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_3116819 : Nat.Prime 3116819 := by
  apply ord_certify (2 : ZMod 3116819) [2, 1558409] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_1558409, by reduce_mod_char; decide⟩

private lemma ord_prime_12941 : Nat.Prime 12941 := by
  apply ord_certify (2 : ZMod 12941) [2, 2, 5, 647] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_1941151 : Nat.Prime 1941151 := by
  apply ord_certify (3 : ZMod 1941151) [2, 3, 5, 5, 12941] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_12941, by reduce_mod_char; decide⟩

private lemma ord_prime_11646907 : Nat.Prime 11646907 := by
  apply ord_certify (2 : ZMod 11646907) [2, 3, 1941151] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_1941151, by reduce_mod_char; decide⟩

private lemma ord_prime_24467076893433443 : Nat.Prime 24467076893433443 := by
  apply ord_certify (2 : ZMod 24467076893433443) [2, 337, 3116819, 11646907] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_3116819, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_11646907, by reduce_mod_char; decide⟩

private lemma ord_prime_30391 : Nat.Prime 30391 := by
  apply ord_certify (3 : ZMod 30391) [2, 3, 5, 1013] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_25929540419 : Nat.Prime 25929540419 := by
  apply ord_certify (2 : ZMod 25929540419) [2, 223, 1913, 30391] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_30391, by reduce_mod_char; decide⟩

private lemma ord_prime_518590808381 : Nat.Prime 518590808381 := by
  apply ord_certify (2 : ZMod 518590808381) [2, 2, 5, 25929540419] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_25929540419, by reduce_mod_char; decide⟩

private lemma ord_prime_19616587 : Nat.Prime 19616587 := by
  apply ord_certify (2 : ZMod 19616587) [2, 3, 11, 29, 37, 277] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_186239092314521 : Nat.Prime 186239092314521 := by
  apply ord_certify (15 : ZMod 186239092314521) [2, 2, 2, 5, 7, 41, 827, 19616587] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_19616587, by reduce_mod_char; decide⟩

private lemma ord_prime_26003074547138051063 : Nat.Prime 26003074547138051063 := by
  apply ord_certify (5 : ZMod 26003074547138051063) [2, 7, 9973, 186239092314521] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_186239092314521, by reduce_mod_char; decide⟩

private lemma ord_prime_4669516433332080193964896543490122829 : Nat.Prime 4669516433332080193964896543490122829 := by
  apply ord_certify (2 : ZMod 4669516433332080193964896543490122829) [2, 2, 7, 83, 149, 518590808381, 26003074547138051063] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_518590808381, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_26003074547138051063, by reduce_mod_char; decide⟩

theorem ord_prime : Nat.Prime 10432944231518126190458416657023933731548823182242327927044209 := by
  apply ord_certify (7 : ZMod 10432944231518126190458416657023933731548823182242327927044209) [2, 2, 2, 2, 3, 83, 22921, 24467076893433443, 4669516433332080193964896543490122829] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_22921, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_24467076893433443, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_4669516433332080193964896543490122829, by reduce_mod_char; decide⟩

end A056826c2Proof

namespace A056826c2Proof.Ordowski

/-- A nontrivial divisor of the quotient, certified without evaluating the quotient. -/
lemma composite_of_residue (p q m : ℕ) (hp : 5 ≤ p) (hq : 1 < q)
    (hlt : q < p ^ 2) (hm : m = (p + 1) * q)
    (hres : (p : ZMod m) ^ p + 1 = 0) :
    ¬ Nat.Prime ((p ^ p + 1) / (p + 1)) := by
  have hd : (p + 1) * q ∣ p ^ p + 1 := by
    rw [← hm, ← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hres
  have hd' : p + 1 ∣ p ^ p + 1 := dvd_trans (dvd_mul_right _ _) hd
  have hdiv : q ∣ (p ^ p + 1) / (p + 1) := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, by rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]⟩
  have small : (p + 1) * q < p ^ p + 1 := by
    calc
      (p + 1) * q < (p + 1) * p ^ 2 := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ ≤ p ^ 2 * p ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = p ^ 4 := by ring
      _ ≤ p ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      _ < p ^ p + 1 := Nat.lt_succ_self _
  intro hprime
  rcases (Nat.dvd_prime hprime).mp hdiv with h | h
  · exact (ne_of_gt hq) h
  · rw [h, Nat.mul_div_cancel' hd'] at small
    exact (lt_irrefl _) small

/-- The factor found by sieving q = 4jp + 1, with j = 17726798566. -/
lemma quotient_composite :
    ¬ Nat.Prime ((10432944231518126190458416657023933731548823182242327927044209 ^ 10432944231518126190458416657023933731548823182242327927044209 + 1) /
      (10432944231518126190458416657023933731548823182242327927044209 + 1)) := by
  refine composite_of_residue 10432944231518126190458416657023933731548823182242327927044209 739770803369733965424101213113449529200394830983843421446516146879217177
    7717987535661795962738452899175509365130353475207480275192735629026849176819306444904386287211704599239046044657615910738732270395170 (by decide) (by decide) (by decide) (by decide) ?_
  reduce_mod_char

end A056826c2Proof.Ordowski

/-- The parent's merged disproof, restated for this edition's copy of `b`. -/
theorem A056826c2Proof.parent_main :
    ¬ (∀ n : ℕ, (OMA.S_oeis_a056826_c2.b n).Prime →
      (((OMA.S_oeis_a056826_c2.b n) ^ (OMA.S_oeis_a056826_c2.b n) + 1) /
        (OMA.S_oeis_a056826_c2.b n + 1)).Prime) := by
  intro h
  have heval : OMA.S_oeis_a056826_c2.b 9 = 10432944231518126190458416657023933731548823182242327927044209 := by decide
  have hp : Nat.Prime (OMA.S_oeis_a056826_c2.b 9) := by
    rw [heval]
    exact A056826c2Proof.ord_prime
  have hq := h 9 hp
  rw [heval] at hq
  exact A056826c2Proof.Ordowski.quotient_composite hq

namespace A056826c2Proof.Noe

open Polynomial

/-- For an odd prime `p` and any integer `x`, `(x + 1) * Φ_{2p}(x) * (x^p - 1) = (x^p + 1) * (x^p - 1)`. -/
lemma cyc_two_mul_eval (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x : ℤ) :
    (x + 1) * (cyclotomic (2 * p) ℤ).eval x * (x ^ p - 1) = (x ^ p + 1) * (x ^ p - 1) := by
  have := Fact.mk hp
  have hnd : ¬ (2 ∣ p) := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hexp := cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hnd ℤ
  have h1 := congrArg (eval x) hexp
  rw [expand_eval, eval_mul, mul_comm p 2] at h1
  have hc : ∀ y : ℤ, (cyclotomic p ℤ).eval y * (y - 1) = y ^ p - 1 := by
    intro y
    have := congrArg (eval y) (cyclotomic_prime_mul_X_sub_one ℤ p)
    simpa using this
  have e1 := hc (x ^ 2)
  have e2 := hc x
  rw [h1] at e1
  -- e1 : Φ2p(x) * Φp(x) * (x^2 - 1) = (x^2)^p - 1
  have : (x + 1) * (cyclotomic (2 * p) ℤ).eval x * (x ^ p - 1)
      = (cyclotomic (2 * p) ℤ).eval x * (cyclotomic p ℤ).eval x * (x ^ 2 - 1) := by
    rw [← e2]; ring
  rw [this, e1, ← pow_mul, mul_comm 2 p, pow_mul]
  ring

lemma odd_prime_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : p + 1 ∣ p ^ p + 1 := by
  have ho : Odd p := hp.odd_of_ne_two hp2
  simpa using ho.nat_add_dvd_pow_add_pow p 1

lemma cyc_value (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (((p ^ p + 1) / (p + 1) : ℕ) : ℤ) = (cyclotomic (2 * p) ℤ).eval (p : ℤ) := by
  obtain ⟨q, hq⟩ := odd_prime_dvd p hp hp2
  have hpos : 0 < p + 1 := by omega
  rw [hq, Nat.mul_div_cancel_left _ hpos]
  have h := cyc_two_mul_eval p hp hp2 (p : ℤ)
  have hne : (p : ℤ) ^ p - 1 ≠ 0 := by
    have h2 : 2 ≤ p := hp.two_le
    have : (2 : ℤ) ≤ (p : ℤ) ^ p := by
      have : (p : ℤ) ≤ (p : ℤ) ^ p := by
        have := Nat.le_self_pow hp.ne_zero p
        exact_mod_cast this
      have : (2 : ℤ) ≤ p := by exact_mod_cast h2
      linarith
    linarith
  have h' := mul_right_cancel₀ hne h
  have hq' : ((p : ℤ) ^ p + 1) = ((p : ℤ) + 1) * (q : ℤ) := by exact_mod_cast hq
  rw [hq'] at h'
  have hne2 : (p : ℤ) + 1 ≠ 0 := by positivity
  exact (mul_left_cancel₀ hne2 h').symm

/-- Noe: the quotient is prime only for prime `k` (for `k ≥ 1`). -/
lemma prime_of_quot_prime (k : ℕ) (hk : 1 ≤ k) (hd : k + 1 ∣ k ^ k + 1)
    (hq : ((k ^ k + 1) / (k + 1)).Prime) : k.Prime := by
  by_contra hkp
  rcases Nat.even_or_odd k with he | ho
  · -- even k
    have h2 : 2 ≤ k := by
      obtain ⟨r, hr⟩ := he; omega
    have hz : ((k : ℤ) - (-1)) ∣ (k : ℤ) ^ k - (-1) ^ k := sub_dvd_pow_sub_pow _ _ _
    rw [he.neg_one_pow] at hz
    have hd' : ((k : ℤ) + 1) ∣ (k : ℤ) ^ k + 1 := by exact_mod_cast hd
    have h3 : ((k : ℤ) + 1) ∣ 2 := by
      have := dvd_sub hd' (by simpa using hz)
      simpa using this
    have := Int.le_of_dvd (by norm_num) h3
    omega
  · have hk1 : k ≠ 1 := by
      rintro rfl
      norm_num at hq
    set a := k.minFac with ha
    have hap : a.Prime := Nat.minFac_prime hk1
    have had : a ∣ k := Nat.minFac_dvd k
    have hak : a < k := by
      rcases lt_or_eq_of_le (Nat.minFac_le (by omega : 0 < k)) with h | h
      · exact h
      · exact absurd (h ▸ hap) hkp
    obtain ⟨m, hm⟩ := had
    have hao : Odd a := by
      rcases hap.eq_two_or_odd' with h | h
      · exfalso
        rw [h] at hm
        rw [hm] at ho
        exact (Nat.not_even_iff_odd.mpr ho) (even_two_mul m)
      · exact h
    have hmo : Odd m := by
      rw [hm] at ho
      exact (Nat.odd_mul.mp ho).2
    have h1 : k + 1 ∣ k ^ a + 1 := by simpa using hao.nat_add_dvd_pow_add_pow k 1
    have h2 : k ^ a + 1 ∣ k ^ k + 1 := by
      have := hmo.nat_add_dvd_pow_add_pow (k ^ a) 1
      rw [← pow_mul, ← hm] at this
      simpa using this
    obtain ⟨r, hr⟩ := h1
    obtain ⟨s, hs⟩ := h2
    have hpos : 0 < k + 1 := by omega
    have hquot : (k ^ k + 1) / (k + 1) = r * s := by
      rw [hs, hr, mul_assoc, Nat.mul_div_cancel_left _ hpos]
    have ha2 : 2 ≤ a := hap.two_le
    have hk2 : 2 ≤ k := by omega
    have hr1 : r ≠ 1 := by
      rintro rfl
      have : k ^ 2 ≤ k ^ a := Nat.pow_le_pow_right (by omega) ha2
      nlinarith
    have hs1 : s ≠ 1 := by
      rintro rfl
      have : k ^ (a + 1) ≤ k ^ k := Nat.pow_le_pow_right (by omega) hak
      rw [pow_succ] at this
      nlinarith [Nat.one_le_pow a k (by omega)]
    rw [hquot] at hq
    rcases Nat.prime_mul_iff.mp hq with ⟨_, h⟩ | ⟨_, h⟩
    · exact hs1 h
    · exact hr1 h

end A056826c2Proof.Noe

theorem OMA.S_oeis_a056826_c2.main_added_aux :
    (∀ k : ℕ, 1 ≤ k → k + 1 ∣ k ^ k + 1 → ((k ^ k + 1) / (k + 1)).Prime →
      k.Prime ∧ (((k ^ k + 1) / (k + 1) : ℕ) : ℤ) = (Polynomial.cyclotomic (2 * k) ℤ).eval (k : ℤ)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      p + 1 ∣ p ^ p + 1 ∧
        (((p ^ p + 1) / (p + 1) : ℕ) : ℤ) = (Polynomial.cyclotomic (2 * p) ℤ).eval (p : ℤ)) := by
  refine ⟨fun k hk hd hq => ?_, fun p hp hp2 => ⟨A056826c2Proof.Noe.odd_prime_dvd p hp hp2,
    A056826c2Proof.Noe.cyc_value p hp hp2⟩⟩
  have hkp := A056826c2Proof.Noe.prime_of_quot_prime k hk hd hq
  have hk2 : k ≠ 2 := by
    rintro rfl
    norm_num at hd
  exact ⟨hkp, A056826c2Proof.Noe.cyc_value k hkp hk2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a056826_c2.main :=
  ⟨A056826c2Proof.parent_main, OMA.S_oeis_a056826_c2.main_added_aux⟩
