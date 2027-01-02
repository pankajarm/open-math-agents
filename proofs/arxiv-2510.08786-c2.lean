import OMAStatements.S_arxiv_2510_08786_c2
import Mathlib

open OMA.S_arxiv_2510_08786_c2

namespace TVUniformBound

private lemma norm_eq_one_of_root {K : Type} [NormedField K] {x : K} {n : ℕ}
    (hn : 1 ≤ n) (hpow : x ^ n = 1) : ‖x‖ = 1 :=
  (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hpow⟩).norm_eq_one

/-- In an ultrametric field, `1 - x` divides `1 - x ^ k` with a cofactor of norm at most one. -/
private lemma norm_pow_sub_one_le {K : Type} [NormedField K] [IsUltrametricDist K] {x : K}
    (hx : ‖x‖ = 1) (k : ℕ) : ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  have hfac : x ^ k - 1 = (∑ i ∈ Finset.range k, x ^ i) * (x - 1) := (geom_sum_mul x k).symm
  have hsum : ‖∑ i ∈ Finset.range k, x ^ i‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun i _ => by rw [norm_pow, hx, one_pow])
  calc ‖x ^ k - 1‖ = ‖∑ i ∈ Finset.range k, x ^ i‖ * ‖x - 1‖ := by rw [hfac, norm_mul]
    _ ≤ 1 * ‖x - 1‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = ‖x - 1‖ := one_mul _

/-- For an element of finite order `q`, the norm of `q` is at most the distance from the element
to one. -/
private lemma norm_natCast_le_norm_sub_one {K : Type} [NormedField K] [IsUltrametricDist K]
    {x : K} {q : ℕ} (hpow : x ^ q = 1) (hne : x ≠ 1) : ‖(q : K)‖ ≤ ‖x - 1‖ := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq
  · simp [hq0, norm_nonneg]
  have hx1 : ‖x‖ = 1 := norm_eq_one_of_root hq hpow
  have hgeom : ∑ i ∈ Finset.range q, x ^ i = 0 := by
    have h := geom_sum_mul x q
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hcast : (q : K) = ∑ i ∈ Finset.range q, (1 - x ^ i) := by
    rw [Finset.sum_sub_distrib, hgeom, Finset.sum_const, Finset.card_range]
    simp
  rw [hcast]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i _ => ?_)
  rw [← norm_neg, neg_sub]
  exact norm_pow_sub_one_le hx1 i

private lemma key {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ} (hp : p.Prime)
    (hcop : ∀ n : ℕ, ¬ p ∣ n → ‖(n : K)‖ = 1) (x : K) (hx : IsRootOfUnity x) (hne : x ≠ 1) :
    ‖(p : K)‖ ≤ ‖x - 1‖ := by
  obtain ⟨a, ha, hpow⟩ := hx
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.2 ⟨a, ha, hpow⟩
  have hx1 : ‖x‖ = 1 := hfin.norm_eq_one
  have hnpos : 0 < orderOf x := hfin.orderOf_pos
  have hn1 : orderOf x ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  have hqprime : (orderOf x).minFac.Prime := Nat.minFac_prime hn1
  have hqdvd : (orderOf x).minFac ∣ orderOf x := Nat.minFac_dvd _
  have hkq : orderOf x / (orderOf x).minFac * (orderOf x).minFac = orderOf x :=
    Nat.div_mul_cancel hqdvd
  have hklt : orderOf x / (orderOf x).minFac < orderOf x :=
    Nat.div_lt_self hnpos hqprime.one_lt
  have hkpos : 0 < orderOf x / (orderOf x).minFac := by
    rcases Nat.eq_zero_or_pos (orderOf x / (orderOf x).minFac) with h | h
    · rw [h, zero_mul] at hkq; omega
    · exact h
  have hxiq : (x ^ (orderOf x / (orderOf x).minFac)) ^ (orderOf x).minFac = 1 := by
    rw [← pow_mul, hkq]
    exact pow_orderOf_eq_one x
  have hxine : x ^ (orderOf x / (orderOf x).minFac) ≠ 1 := by
    intro h
    have hdvd : orderOf x ∣ orderOf x / (orderOf x).minFac := orderOf_dvd_of_pow_eq_one h
    have := Nat.le_of_dvd hkpos hdvd
    omega
  have hpq : ‖(p : K)‖ ≤ ‖((orderOf x).minFac : K)‖ := by
    by_cases he : p = (orderOf x).minFac
    · rw [he]
    · have hnd : ¬ p ∣ (orderOf x).minFac := fun hd =>
        he ((Nat.prime_dvd_prime_iff_eq hp hqprime).mp hd)
      rw [hcop _ hnd]
      exact IsUltrametricDist.norm_natCast_le_one K p
  calc ‖(p : K)‖ ≤ ‖((orderOf x).minFac : K)‖ := hpq
    _ ≤ ‖x ^ (orderOf x / (orderOf x).minFac) - 1‖ := norm_natCast_le_norm_sub_one hxiq hxine
    _ ≤ ‖x - 1‖ := norm_pow_sub_one_le hx1 _

end TVUniformBound

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08786_c2.main := by
  intro K _ _ p hp hcop _
  have key := TVUniformBound.key (K := K) hp hcop
  refine ⟨key, ?_, ?_⟩
  · intro N x y hx hyN hxN
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h, pow_zero] at hxN; exact absurd rfl hxN
      · exact h
    have hy1 : ‖y‖ = 1 := TVUniformBound.norm_eq_one_of_root hN hyN
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, norm_zero] at hy1
      norm_num at hy1
    obtain ⟨a, ha, hxa⟩ := hx
    have hru : IsRootOfUnity (x * y⁻¹) := by
      refine ⟨a * N, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
      rw [mul_pow, pow_mul, hxa, one_pow, one_mul, inv_pow, mul_comm a N, pow_mul, hyN,
        one_pow, inv_one]
    have hne : x * y⁻¹ ≠ 1 := by
      intro h
      have hxy : x = y := by
        field_simp at h
        exact h
      rw [hxy] at hxN
      exact hxN hyN
    have hfac : x - y = y * (x * y⁻¹ - 1) := by
      field_simp
    calc ‖(p : K)‖ ≤ ‖x * y⁻¹ - 1‖ := key _ hru hne
      _ = ‖y‖ * ‖x * y⁻¹ - 1‖ := by rw [hy1, one_mul]
      _ = ‖x - y‖ := by rw [← norm_mul, ← hfac]
  · intro m N x hx hi
    obtain ⟨i, hi⟩ := hi
    obtain ⟨a, ha, hxa⟩ := hx i
    refine ⟨i, key _ ⟨a, ha, ?_⟩ hi⟩
    rw [← pow_mul, mul_comm N a, pow_mul, hxa, one_pow]
