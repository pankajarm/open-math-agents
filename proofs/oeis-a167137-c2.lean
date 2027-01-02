import OMAStatements.S_oeis_a167137_c2
import Mathlib

/-!
# A167137: Bala's periodicity conjectures and the integer-series conjecture

Parts (i), (ii) are the proof file now on upstream main for oeis-a167137 (merged proof PRs #18791
by @pattie7703, #51708 by @romechenko, #115298 by @bepolabs), copied with the namespace renamed
to `P167137c2`; its own method note follows below.
Sequence and conjectures: Paul D. Hanna and Peter Bala, https://oeis.org/A167137.

Part (iii) is in namespace `Hanna137`. `expLog` proves exp(log(1+x)) = 1+x from the
differential equation (1+x) E' = E; hence exp(c log(1+x)) = (1+x)^c (`subst_rescale_exp`).
`coeff_subst_log_congr`: the x^N coefficient after substituting log(1+x) depends only on the
coefficients up to x^N. `Rep N b` says b(n) = Sum w_x c_x^n for n <= N with integer w_x and
natural c_x; it is closed under products (`rep_mul`, `rep_pow`), holds for a by the copied
surjection formula (`rep_a`), and gives an integer x^N coefficient Sum w_x C(c_x, N)
(`coeff_of_rep`).
-/


/-
A167137: the sum over j of p(j) j! S(n,j), with p the partition numbers, is eventually periodic
modulo k with period phi(k); the same holds for an arbitrary integer weight in place of p.

Method, for any S with the Stirling recurrence S(n+1, j+1) = (j+1) S(n, j+1) + S(n, j):
- surj: S(n,j) j! = sum over i <= j of (-1)^(j+i) C(j,i) i^n (the number of surjections), by
  induction on n, using i C(j+1,i) = (j+1) (C(j+1,i) - C(j,i)).
- pow_per: a^(n+d) = a^n modulo k whenever n >= k and phi(k) divides d, by strong induction on k
  (Euler when gcd(a,k) = 1, otherwise split off g = gcd(a,k) and use the case k/g).
- genper: for n >= k the terms with j >= k vanish modulo k because k divides j!, and each
  remaining term is an integer combination of powers i^n.
-/


namespace P167137c2

lemma pow_per : ∀ k : ℕ, 0 < k → ∀ a n d : ℕ, k ≤ n → k.totient ∣ d →
    a ^ (n + d) ≡ a ^ n [MOD k] := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk a n d hn hd
    rcases Nat.eq_or_lt_of_le (Nat.gcd_pos_of_pos_right a hk) with h | h
    · obtain ⟨t, rfl⟩ := hd
      simpa only [one_pow, mul_one, ← pow_mul, ← pow_add] using
        ((Nat.ModEq.pow_totient h.symm).pow t).mul_left (a ^ n)
    · obtain ⟨a', ha⟩ := Nat.gcd_dvd_left a k
      obtain ⟨q, hq⟩ := Nat.gcd_dvd_right a k
      generalize a.gcd k = g at h ha hq
      subst a k
      have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      have hle := Nat.mul_le_mul_right q h
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hd' := (Nat.totient_dvd_of_dvd (dvd_mul_left q g)).trans hd
      have hmod := ((ih q (by omega) hq (g*a') m d (by omega) hd').mul_left' g).mul_left a'
      convert hmod using 1 <;> ring

lemma chooseK (j i : ℕ) : (i : ℤ) * ((j + 1).choose i : ℤ) =
    (j + 1) * (((j + 1).choose i : ℤ) - (j.choose i : ℤ)) := by
  rcases i with _ | m
  · simp
  · have h1 := Nat.add_one_mul_choose_eq j m
    have h2 := Nat.choose_succ_succ j m
    zify at h1 h2
    push_cast
    linear_combination -h1 - (j + 1 : ℤ) * h2

lemma surj (S : ℕ → ℕ → ℕ) (h00 : S 0 0 = 1) (hn0 : ∀ n, S (n + 1) 0 = 0)
    (h0j : ∀ j, S 0 (j + 1) = 0)
    (hrec : ∀ n j, S (n + 1) (j + 1) = (j + 1) * S n (j + 1) + S n j) :
    ∀ n j : ℕ, (S n j : ℤ) * (j.factorial : ℤ) =
      ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j + i) * (j.choose i : ℤ) * (i : ℤ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro j
    simp_rw [pow_zero, mul_one, pow_add, mul_assoc, ← Finset.mul_sum, Int.alternating_sum_range_choose]
    cases j <;> simp [h00, h0j]
  | succ n ih =>
    intro j
    rcases j with _ | j
    · simp [hn0]
    · have ih1 := ih (j + 1)
      have ih0 := ih j
      have ext : ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j + i) * (j.choose i : ℤ) * (i : ℤ) ^ n =
          ∑ i ∈ Finset.range (j + 1 + 1), (-1 : ℤ) ^ (j + i) * (j.choose i : ℤ) * (i : ℤ) ^ n := by
        rw [Finset.sum_range_succ _ (j + 1)]
        simp [Nat.choose_succ_self]
      rw [ext] at ih0
      have lhs : (S (n + 1) (j + 1) : ℤ) * ((j + 1).factorial : ℤ) =
          (j + 1) * ((S n (j + 1) : ℤ) * ((j + 1).factorial : ℤ)) +
            (j + 1) * ((S n j : ℤ) * (j.factorial : ℤ)) := by
        rw [hrec, Nat.factorial_succ]
        push_cast
        ring
      rw [lhs, ih1, ih0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have K := chooseK j i
      have s : (-1 : ℤ) ^ (j + i) = -(-1) ^ (j + 1 + i) := by
        rw [show j + 1 + i = j + i + 1 by ring, pow_succ]
        ring
      rw [s, pow_succ]
      linear_combination (-((-1 : ℤ) ^ (j + 1 + i)) * (i : ℤ) ^ n) * K

lemma genper (S : ℕ → ℕ → ℕ) (h00 : S 0 0 = 1) (hn0 : ∀ n, S (n + 1) 0 = 0)
    (h0j : ∀ j, S 0 (j + 1) = 0)
    (hrec : ∀ n j, S (n + 1) (j + 1) = (j + 1) * S n (j + 1) + S n j)
    (g : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : k ≤ n) :
    (∑ j ∈ Finset.range (n + k.totient + 1),
        (S (n + k.totient) j : ℤ) * (j.factorial : ℤ) * g j) ≡
      ∑ j ∈ Finset.range (n + 1), (S n j : ℤ) * (j.factorial : ℤ) * g j [ZMOD k] := by
  have trunc : ∀ m : ℕ, k ≤ m →
      (∑ j ∈ Finset.range (m + 1), (S m j : ℤ) * (j.factorial : ℤ) * g j) ≡
        ∑ j ∈ Finset.range k, (S m j : ℤ) * (j.factorial : ℤ) * g j [ZMOD k] := by
    intro m hm
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ m + 1),
      Int.modEq_iff_dvd, sub_add_cancel_left]
    refine dvd_neg.2 (Finset.dvd_sum fun j hj => ?_)
    have hj' : k ≤ j := (Finset.mem_Ico.1 hj).1
    exact Dvd.dvd.mul_right
      (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial hk hj')) _) _
  refine (trunc _ (by omega)).trans (Int.ModEq.trans ?_ (trunc n hn).symm)
  refine Int.ModEq.sum fun j _ => Int.ModEq.mul_right _ ?_
  rw [surj S h00 hn0 h0j hrec, surj S h00 hn0 h0j hrec]
  refine Int.ModEq.sum fun i _ => Int.ModEq.mul_left _ ?_
  exact_mod_cast Int.natCast_modEq_iff.2 (pow_per k hk i n k.totient hn dvd_rfl)

lemma main' (S : ℕ → ℕ → ℕ) (h00 : S 0 0 = 1) (hn0 : ∀ n, S (n + 1) 0 = 0)
    (h0j : ∀ j, S 0 (j + 1) = 0)
    (hrec : ∀ n j, S (n + 1) (j + 1) = (j + 1) * S n (j + 1) + S n j) (P : ℕ → ℕ) :
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∑ j ∈ Finset.range (n + Nat.totient k + 1), P j * j.factorial * S (n + Nat.totient k) j) ≡
        ∑ j ∈ Finset.range (n + 1), P j * j.factorial * S n j [MOD k]) ∧
    (∀ (g : ℕ → ℤ) (k : ℕ), 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∑ j ∈ Finset.range (n + Nat.totient k + 1),
          g j * (j.factorial : ℤ) * (S (n + Nat.totient k) j : ℤ)) ≡
        ∑ j ∈ Finset.range (n + 1), g j * (j.factorial : ℤ) * (S n j : ℤ) [ZMOD k]) := by
  have G : ∀ (g : ℕ → ℤ) (k : ℕ), 1 ≤ k → ∀ n : ℕ, k ≤ n →
      (∑ j ∈ Finset.range (n + Nat.totient k + 1),
          g j * (j.factorial : ℤ) * (S (n + Nat.totient k) j : ℤ)) ≡
        ∑ j ∈ Finset.range (n + 1), g j * (j.factorial : ℤ) * (S n j : ℤ) [ZMOD k] := by
    intro g k hk n hn
    have e : ∀ m, ∑ j ∈ Finset.range (m + 1), g j * (j.factorial : ℤ) * (S m j : ℤ) =
        ∑ j ∈ Finset.range (m + 1), (S m j : ℤ) * (j.factorial : ℤ) * g j :=
      fun m => Finset.sum_congr rfl fun j _ => by ring
    rw [e, e]
    exact genper S h00 hn0 h0j hrec g k hk n hn
  refine ⟨fun k hk => ⟨k, fun n hn => ?_⟩, fun g k hk => ⟨k, fun n hn => G g k hk n hn⟩⟩
  exact_mod_cast G (fun j => (P j : ℤ)) k hk n hn

end P167137c2

namespace Hanna137
open PowerSeries

lemma one_add_X_mul_dlog : (1 + X : ℚ⟦X⟧) * d⁄dX ℚ (log ℚ) = 1 := by
  rw [deriv_log]
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul]
    simp [coeff_one, pow_succ]

lemma cc_E : constantCoeff ((exp ℚ).subst (log ℚ)) = 1 := by
  have h1 : (exp ℚ).subst (log ℚ) = (exp ℚ - 1).subst (log ℚ) + 1 := by
    rw [subst_sub HasSubst.log, ← coe_substAlgHom HasSubst.log, map_one]; ring
  have h2 : MvPowerSeries.constantCoeff ((exp ℚ - 1).subst (log ℚ)) = 0 :=
    constantCoeff_subst_eq_zero (constantCoeff_log (A := ℚ)) _ (by simp [constantCoeff_exp])
  rw [h1, map_add]
  erw [h2]
  simp

lemma expLog : (exp ℚ).subst (log ℚ) = 1 + X := by
  set E : ℚ⟦X⟧ := (exp ℚ).subst (log ℚ) with hE
  have hd : d⁄dX ℚ E = E * d⁄dX ℚ (log ℚ) := by
    rw [hE, derivative_subst HasSubst.log, derivative_exp]
  have key : (1 + X) * d⁄dX ℚ E = E := by
    rw [hd, mul_comm E, ← mul_assoc, one_add_X_mul_dlog, one_mul]
  set F : ℚ⟦X⟧ := E - (1 + X) with hF
  have keyF : (1 + X) * d⁄dX ℚ F = F := by
    rw [hF, map_sub, mul_sub, key, map_add, derivative_one, derivative_X]; ring
  have c0 : coeff 0 F = 0 := by
    rw [hF, map_sub, coeff_zero_eq_constantCoeff_apply, cc_E]; simp
  have hrec : ∀ n : ℕ, ((n : ℚ) + 1) * coeff (n + 1) F = (1 - n) * coeff n F := by
    intro n
    have := congrArg (coeff n) keyF
    rw [add_mul, one_mul, map_add] at this
    rcases n with _ | n
    · simp [coeff_derivative] at this ⊢; linarith
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative] at this
      push_cast at this ⊢
      linarith
  have hz : ∀ n, coeff n F = 0 := by
    intro n
    induction n with
    | zero => exact c0
    | succ n ih =>
      have := hrec n
      rw [ih, mul_zero] at this
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp this).resolve_left hne
  have : F = 0 := by ext n; simpa using hz n
  rw [hF, sub_eq_zero] at this
  exact this

lemma subst_rescale_exp (k : ℕ) : (rescale (k : ℚ) (exp ℚ)).subst (log ℚ) = (1 + X) ^ k := by
  rw [← exp_pow_eq_rescale_exp, subst_pow HasSubst.log, expLog]

lemma coeff_subst_log_congr (N : ℕ) (f g : ℚ⟦X⟧) (h : ∀ d ≤ N, coeff d f = coeff d g) :
    coeff N (f.subst (log ℚ)) = coeff N (g.subst (log ℚ)) := by
  have hdvd : (X : ℚ⟦X⟧) ^ (N + 1) ∣ f - g := by
    rw [X_pow_dvd_iff]; intro m hm; rw [map_sub, h m (by omega), sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hs : (f - g).subst (log ℚ) = (log ℚ) ^ (N + 1) * q.subst (log ℚ) := by
    rw [hq, subst_mul HasSubst.log, subst_pow HasSubst.log, subst_X HasSubst.log]
  have hx : (X : ℚ⟦X⟧) ∣ log ℚ := X_dvd_iff.mpr constantCoeff_log
  have h2 : (X : ℚ⟦X⟧) ^ (N + 1) ∣ (f - g).subst (log ℚ) := by
    rw [hs]; exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hx _) _
  have h3 := X_pow_dvd_iff.mp h2 N (by omega)
  rw [subst_sub HasSubst.log, map_sub, sub_eq_zero] at h3
  exact h3

def Rep (N : ℕ) (b : ℕ → ℤ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (w : ι → ℤ) (f : ι → ℕ), ∀ n ≤ N, b n = ∑ x ∈ s, w x * (f x : ℤ) ^ n

lemma rep_one (N : ℕ) : Rep N (fun _ => 1) :=
  ⟨Unit, Finset.univ, fun _ => 1, fun _ => 1, fun n _ => by simp⟩

lemma rep_mul {N : ℕ} {b c : ℕ → ℤ} (hb : Rep N b) (hc : Rep N c) : Rep N (fun n => b n * c n) := by
  obtain ⟨ι, s, w, f, hf⟩ := hb
  obtain ⟨κ, t, v, g, hg⟩ := hc
  refine ⟨ι × κ, s ×ˢ t, fun p => w p.1 * v p.2, fun p => f p.1 * g p.2, fun n hn => ?_⟩
  show b n * c n = _
  rw [hf n hn, hg n hn, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  push_cast; ring

lemma rep_pow {N : ℕ} {b : ℕ → ℤ} (hb : Rep N b) (m : ℕ) : Rep N (fun n => b n ^ m) := by
  induction m with
  | zero => simpa using rep_one N
  | succ m ih => simpa [pow_succ] using rep_mul ih hb

lemma coeff_one_add_X_pow (k N : ℕ) : coeff N ((1 + X : ℚ⟦X⟧) ^ k) = (k.choose N : ℚ) := by
  have h : (1 + X : ℚ⟦X⟧) ^ k = (((1 : Polynomial ℚ) + Polynomial.X) ^ k : Polynomial ℚ) := by simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

lemma coeff_of_rep {N : ℕ} {b : ℕ → ℤ} (hb : Rep N b) :
    ∃ z : ℤ, coeff N ((mk fun n => (b n : ℚ) / (n.factorial : ℚ)).subst (log ℚ)) = z := by
  obtain ⟨ι, s, w, f, hf⟩ := hb
  refine ⟨∑ x ∈ s, w x * ((f x).choose N : ℤ), ?_⟩
  set g : ℚ⟦X⟧ := ∑ x ∈ s, (w x : ℚ) • rescale (f x : ℚ) (exp ℚ) with hg
  have h1 : coeff N ((mk fun n => (b n : ℚ) / (n.factorial : ℚ)).subst (log ℚ)) =
      coeff N (g.subst (log ℚ)) := by
    refine coeff_subst_log_congr N _ _ fun d hd => ?_
    rw [coeff_mk, hf d hd, hg, map_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_smul, coeff_rescale, coeff_exp]
    simp [div_eq_mul_inv, mul_assoc]
  have h2 : g.subst (log ℚ) = ∑ x ∈ s, (w x : ℚ) • (1 + X : ℚ⟦X⟧) ^ (f x) := by
    rw [hg, ← coe_substAlgHom HasSubst.log, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, coe_substAlgHom, subst_rescale_exp]
  rw [h1, h2, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_smul, coeff_one_add_X_pow, smul_eq_mul]

lemma stirling2_eq_zero : ∀ n j : ℕ, n < j → OMA.S_oeis_a167137_c2.stirling2 n j = 0 := by
  intro n
  induction n with
  | zero => intro j hj; obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩; rfl
  | succ n ih =>
    intro j hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [OMA.S_oeis_a167137_c2.stirling2, ih (j + 1) (by omega), ih j (by omega), mul_zero, add_zero]

lemma rep_a (N : ℕ) : Rep N (fun n => (OMA.S_oeis_a167137_c2.a n : ℤ)) := by
  refine ⟨ℕ × ℕ, Finset.range (N + 1) ×ˢ Finset.range (N + 1),
    fun p => (Fintype.card (Nat.Partition p.1) : ℤ) * ((-1 : ℤ) ^ (p.1 + p.2) * (p.1.choose p.2 : ℤ)),
    fun p => p.2, fun n hn => ?_⟩
  have S := P167137c2.surj OMA.S_oeis_a167137_c2.stirling2 rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  have e1 : (OMA.S_oeis_a167137_c2.a n : ℤ) = ∑ j ∈ Finset.range (N + 1),
      (Fintype.card (Nat.Partition j) : ℤ) * ((OMA.S_oeis_a167137_c2.stirling2 n j : ℤ) * (j.factorial : ℤ)) := by
    rw [OMA.S_oeis_a167137_c2.a]; push_cast
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n + 1 ≤ N + 1))]
    · exact Finset.sum_congr rfl fun j _ => by ring
    · intro j _ hj
      rw [Finset.mem_range] at hj
      simp [stirling2_eq_zero n j (by omega)]
  show (OMA.S_oeis_a167137_c2.a n : ℤ) = _
  rw [e1, Finset.sum_product]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [S, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr
    (by rw [Finset.mem_range] at hj; omega : j + 1 ≤ N + 1))]
  · exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _ hi
    rw [Finset.mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (by omega : j < i)]


lemma integral (m : ℕ) : ∃ G : PowerSeries ℤ,
    PowerSeries.map (Int.castRingHom ℚ) G = OMA.S_oeis_a167137_c2.hannaSeries m := by
  have h : ∀ N, ∃ z : ℤ, coeff N (OMA.S_oeis_a167137_c2.hannaSeries m) = z := by
    intro N
    obtain ⟨z, hz⟩ := coeff_of_rep (rep_pow (rep_a N) m)
    refine ⟨z, ?_⟩
    rw [← hz, OMA.S_oeis_a167137_c2.hannaSeries, OMA.S_oeis_a167137_c2.egfPow]
    push_cast
    rfl
  refine ⟨mk fun N => (h N).choose, ?_⟩
  ext N
  rw [coeff_map, coeff_mk]
  exact ((h N).choose_spec).symm

end Hanna137

theorem OMA.solution : type_of% @OMA.S_oeis_a167137_c2.main := by
  refine ⟨P167137c2.main' OMA.S_oeis_a167137_c2.stirling2 rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun j => Fintype.card (Nat.Partition j)), fun m _ => Hanna137.integral m⟩
