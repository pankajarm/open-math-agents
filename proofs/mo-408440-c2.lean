import OMAStatements.S_mo_408440_c2
import Mathlib

namespace W4a408440

open OMA.S_mo_408440_c2 Finset

/-- The orbit in `ℤ`. -/
def orb (φ : Polynomial ℤ) (α : ℤ) (n : ℕ) : ℤ := (fun x : ℤ => φ.eval x)^[n] α

theorem orb_succ (φ : Polynomial ℤ) (α : ℤ) (n : ℕ) : orb φ α (n + 1) = φ.eval (orb φ α n) :=
  Function.iterate_succ_apply' _ _ _

/-- An infinite orbit has no repetition. -/
theorem orb_inj {φ : Polynomial ℤ} {α : ℤ} (h : (Set.range (orb φ α)).Infinite) : Function.Injective (orb φ α) := by
  have aux : ∀ i j, i < j → orb φ α i ≠ orb φ α j := by
    intro i j hij he
    apply h
    have hper : ∀ n, i ≤ n → ∃ k < j, orb φ α n = orb φ α k := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact ⟨i, hij, rfl⟩
      | succ n _ ih =>
        obtain ⟨k, hk, hk'⟩ := ih
        rw [orb_succ, hk', ← orb_succ]
        rcases Nat.lt_or_ge (k + 1) j with h1 | h1
        · exact ⟨k + 1, h1, rfl⟩
        · have : k + 1 = j := by omega
          exact ⟨i, hij, by rw [this, he]⟩
    refine ((Set.finite_Iio j).image (orb φ α)).subset ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn : i ≤ n
    · obtain ⟨k, hk, hk'⟩ := hper n hn
      exact ⟨k, hk, hk'.symm⟩
    · exact ⟨n, by simp only [Set.mem_Iio]; omega, rfl⟩
  intro i j he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact aux i j h1 he
  · exact aux j i h1 he.symm

/-- Doubly exponential growth. -/
theorem growth (φ : Polynomial ℤ) (α : ℤ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ n, (orb φ α n).natAbs ≤ 2 ^ (D ^ (n + 1)) := by
  let S : ℕ := ∑ i ∈ range (φ.natDegree + 1), (φ.coeff i).natAbs
  let E : ℕ := S + α.natAbs + 1
  refine ⟨E + φ.natDegree, by omega, fun n => ?_⟩
  set D := E + φ.natDegree with hD
  have hS : S ≤ 2 ^ E := (by omega : S ≤ E).trans Nat.lt_two_pow_self.le
  induction n with
  | zero =>
    change α.natAbs ≤ _
    calc α.natAbs ≤ E := by omega
      _ ≤ D ^ (0 + 1) := by rw [zero_add, pow_one]; omega
      _ ≤ _ := Nat.lt_two_pow_self.le
  | succ n ih =>
    rw [orb_succ, Polynomial.eval_eq_sum_range]
    set x := orb φ α n
    set L := D ^ (n + 1)
    have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
    calc (∑ i ∈ range (φ.natDegree + 1), φ.coeff i * x ^ i).natAbs
        ≤ ∑ i ∈ range (φ.natDegree + 1), (φ.coeff i * x ^ i).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ i ∈ range (φ.natDegree + 1), (φ.coeff i).natAbs * 2 ^ (L * φ.natDegree) := by
          refine sum_le_sum fun i hi => ?_
          rw [Int.natAbs_mul, Int.natAbs_pow]
          refine Nat.mul_le_mul_left _ ?_
          calc x.natAbs ^ i ≤ (2 ^ L) ^ i := Nat.pow_le_pow_left ih i
            _ = 2 ^ (L * i) := (pow_mul _ _ _).symm
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
                (Nat.mul_le_mul_left _ (by have := mem_range.mp hi; omega))
      _ = S * 2 ^ (L * φ.natDegree) := (sum_mul _ _ _).symm
      _ ≤ 2 ^ E * 2 ^ (L * φ.natDegree) := Nat.mul_le_mul_right _ hS
      _ = 2 ^ (E + L * φ.natDegree) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (D ^ (n + 1 + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          rw [pow_succ]
          change _ ≤ L * D
          rw [hD]
          nlinarith

theorem size_pos (φ : Polynomial ℤ) (α : ℤ) (p : Nat.Primes) : 0 < orbitSize φ α p := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)

/-- A prime with a small orbit divides a difference of two early orbit points. -/
theorem prime_dvd (φ : Polynomial ℤ) (α : ℤ) (p : Nat.Primes) :
    ∃ i ≤ orbitSize φ α p, ∃ j ≤ orbitSize φ α p, i < j ∧ ((p : ℕ) : ℤ) ∣ orb φ α j - orb φ α i := by
  classical
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  set m := orbitSize φ α p with hm
  let f : ℕ → ZMod p := fun n => ((orb φ α n : ℤ) : ZMod p)
  have hcard : (Set.range f).toFinite.toFinset.card < (range (m + 1)).card := by
    rw [card_range, ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact Nat.lt_succ_self _
  obtain ⟨i, hi, j, hj, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f)
    (fun n _ => by simp)
  rw [mem_range] at hi hj
  have key : ∀ i j, f i = f j → ((p : ℕ) : ℤ) ∣ orb φ α j - orb φ α i := fun i j h =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, by omega, j, by omega, h, key i j he⟩
  · exact ⟨j, by omega, i, by omega, h, key j i he.symm⟩

/-- The number of primes with orbit size `m` is at most exponential in `m`. -/
theorem count {φ : Polynomial ℤ} {α : ℤ} (h : (Set.range (orb φ α)).Infinite) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ (m : ℕ) (u : Finset Nat.Primes), (∀ p ∈ u, orbitSize φ α p = m) → u.card ≤ D ^ (m + 1) := by
  classical
  obtain ⟨D, hD, hg⟩ := growth φ α
  have hinj := orb_inj h
  refine ⟨8 * D, by omega, fun m u hu => ?_⟩
  let P : Finset (ℕ × ℕ) := (range (m + 1) ×ˢ range (m + 1)).filter fun z => z.1 < z.2
  let N : ℕ := ∏ z ∈ P, (orb φ α z.2 - orb φ α z.1).natAbs
  have hN0 : N ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun z hz => ?_
    rw [Int.natAbs_ne_zero, sub_ne_zero]
    exact fun he => absurd (hinj he) (ne_of_gt (mem_filter.mp hz).2)
  have hdvd : ∀ p ∈ u, (p : ℕ) ∣ N := by
    intro p hp
    obtain ⟨i, hi, j, hj, hij, hd⟩ := prime_dvd φ α p
    rw [hu p hp] at hi hj
    refine (Int.natCast_dvd.mp hd).trans (dvd_prod_of_mem (fun z : ℕ × ℕ => (orb φ α z.2 - orb φ α z.1).natAbs)
      (show (i, j) ∈ P from mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hij⟩))
  have h1 : 2 ^ u.card ≤ N := by
    have hp : ∏ p ∈ u, (p : ℕ) ∣ N := by
      rw [← prod_image (f := fun n : ℕ => n) (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]
      refine Finset.prod_primes_dvd _ ?_ ?_
      · intro n hn
        obtain ⟨p, _, rfl⟩ := mem_image.mp hn
        exact p.2.prime
      · intro n hn
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
        exact hdvd p hp
    refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hp)
    rw [← prod_const]
    exact prod_le_prod' fun p _ => p.2.two_le
  have hDm : 1 ≤ D ^ (m + 1) := Nat.one_le_pow _ _ hD
  have h2 : N ≤ 2 ^ (2 * D ^ (m + 1) * ((m + 1) * (m + 1))) := by
    calc N ≤ ∏ _z ∈ P, 2 ^ (2 * D ^ (m + 1)) := by
          refine prod_le_prod' fun z hz => ?_
          have hz' := mem_product.mp (mem_filter.mp hz).1
          have b : ∀ k ∈ range (m + 1), (orb φ α k).natAbs ≤ 2 ^ (D ^ (m + 1)) := fun k hk =>
            (hg k).trans (Nat.pow_le_pow_right (by norm_num)
              (Nat.pow_le_pow_right hD (by have := mem_range.mp hk; omega)))
          calc _ ≤ (orb φ α z.2).natAbs + (orb φ α z.1).natAbs := Int.natAbs_sub_le _ _
            _ ≤ 2 ^ (D ^ (m + 1)) + 2 ^ (D ^ (m + 1)) := Nat.add_le_add (b _ hz'.2) (b _ hz'.1)
            _ = 2 ^ (D ^ (m + 1) + 1) := by rw [pow_succ]; ring
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ (2 * D ^ (m + 1))) ^ P.card := prod_const _
      _ ≤ (2 ^ (2 * D ^ (m + 1))) ^ ((m + 1) * (m + 1)) := by
          refine Nat.pow_le_pow_right (by positivity) ((card_filter_le _ _).trans ?_)
          rw [card_product, card_range]
      _ = _ := (pow_mul _ _ _).symm
  have h3 := (Nat.pow_le_pow_iff_right (by norm_num)).mp (h1.trans h2)
  have h4 : m + 1 ≤ 2 ^ (m + 1) := Nat.lt_two_pow_self.le
  have h5 : 2 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  calc u.card ≤ 2 * D ^ (m + 1) * ((m + 1) * (m + 1)) := h3
    _ ≤ 2 ^ (m + 1) * D ^ (m + 1) * (2 ^ (m + 1) * 2 ^ (m + 1)) := by gcongr
    _ = (8 * D) ^ (m + 1) := by
        rw [show 8 * D = 2 * D * (2 * 2) by ring, mul_pow, mul_pow, mul_pow]

/-- A finite set of primes with at most `K` elements has `∑ log p / p` at most quadratic in `log K`. -/
theorem sum_log_div (u : Finset Nat.Primes) (K : ℕ) (hK : 3 ≤ K) (hu : u.card ≤ K) :
    ∑ p ∈ u, Real.log (p : ℕ) / (p : ℕ) ≤ Real.log K * (2 + Real.log K) := by
  classical
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlogK : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  rw [← sum_filter_add_sum_filter_not u (fun p : Nat.Primes => (p : ℕ) ≤ K)]
  have h1 : ∑ p ∈ u.filter (fun p : Nat.Primes => (p : ℕ) ≤ K), Real.log (p : ℕ) / (p : ℕ) ≤ Real.log K * (1 + Real.log K) := by
    calc ∑ p ∈ u.filter (fun p : Nat.Primes => (p : ℕ) ≤ K), Real.log (p : ℕ) / (p : ℕ)
        ≤ ∑ p ∈ u.filter (fun p : Nat.Primes => (p : ℕ) ≤ K), Real.log K * ((p : ℕ) : ℝ)⁻¹ := by
          refine sum_le_sum fun p hp => ?_
          have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right (Real.log_le_log hp0 ?_) (by positivity)
          exact_mod_cast (mem_filter.mp hp).2
      _ = Real.log K * ∑ n ∈ (u.filter (fun p : Nat.Primes => (p : ℕ) ≤ K)).image (fun p : Nat.Primes => (p : ℕ)), (n : ℝ)⁻¹ := by
          rw [← mul_sum]
          congr 1
          exact (sum_image (f := fun n : ℕ => (n : ℝ)⁻¹) (g := fun p : Nat.Primes => (p : ℕ))
            fun a _ b _ h => Subtype.ext h).symm
      _ ≤ Real.log K * ∑ n ∈ Icc 1 K, (n : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ hlogK
          refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => by positivity
          intro n hn
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
          exact mem_Icc.mpr ⟨p.2.pos, (mem_filter.mp hp).2⟩
      _ ≤ Real.log K * (1 + Real.log K) := by
          refine mul_le_mul_of_nonneg_left ?_ hlogK
          have := harmonic_le_one_add_log K
          rw [harmonic_eq_sum_Icc] at this
          push_cast at this
          exact this
  have h2 : ∑ p ∈ u.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ K), Real.log (p : ℕ) / (p : ℕ) ≤ Real.log K := by
    have hb : ∀ p ∈ u.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ K), Real.log (p : ℕ) / (p : ℕ) ≤ Real.log K / K := by
      intro p hp
      have hp' : (K : ℝ) ≤ (p : ℕ) := by exact_mod_cast (not_le.mp (mem_filter.mp hp).2).le
      have he : Real.exp 1 ≤ K := by
        have : (3 : ℝ) ≤ K := by exact_mod_cast hK
        linarith [Real.exp_one_lt_d9]
      exact Real.log_div_self_antitoneOn he (he.trans hp') hp'
    calc _ ≤ (u.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ K)).card • (Real.log K / K) := sum_le_card_nsmul _ _ _ hb
      _ ≤ K * (Real.log K / K) := by
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (card_filter_le _ _).trans hu
      _ = Real.log K := by field_simp
  linarith

end W4a408440

open W4a408440 OMA.S_mo_408440_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_408440_c2.main := by
  classical
  intro φ α s l hs hl
  let t : Nat.Primes → ℝ := fun p => Real.log (p : ℕ) / ((p : ℕ) * Real.exp (s * (orbitSize φ α p : ℝ) ^ l))
  have hlog : ∀ p : Nat.Primes, 0 ≤ Real.log (p : ℕ) := fun p => Real.log_natCast_nonneg _
  have ht0 : ∀ p, 0 ≤ t p := fun p => div_nonneg (hlog p) (by positivity)
  change Summable t ↔ (Set.range (orb φ α)).Infinite
  constructor
  · -- a finite orbit gives a divergent series
    intro hsum
    by_contra hfin
    rw [Set.not_infinite] at hfin
    let M : ℕ := (Set.range (orb φ α)).ncard
    have hM : ∀ p : Nat.Primes, orbitSize φ α p ≤ M := by
      intro p
      have : (Set.range fun n : ℕ => ((orb φ α n : ℤ) : ZMod p)) = (fun z : ℤ => (z : ZMod p)) '' Set.range (orb φ α) := by
        rw [← Set.range_comp]; rfl
      change (Set.range fun n : ℕ => ((orb φ α n : ℤ) : ZMod p)).ncard ≤ _
      rw [this]
      exact Set.ncard_image_le hfin
    let e : ℝ := Real.exp (s * (M : ℝ) ^ l)
    have he : 0 < e := Real.exp_pos _
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply Nat.Primes.not_summable_one_div
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) (hsum.mul_left (e / Real.log 2))
    have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have h2 : Real.log 2 ≤ Real.log (p : ℕ) := Real.log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)
    have h3 : Real.exp (s * (orbitSize φ α p : ℝ) ^ l) ≤ e := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs.le)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM p) (by linarith)
    have h4 : 1 / ((p : ℕ) : ℝ) = e / Real.log 2 * (Real.log 2 / ((p : ℕ) * e)) := by field_simp
    rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div₀ (hlog p) h2 (by positivity) (mul_le_mul_of_nonneg_left h3 hp0.le)
  · intro hinf
    obtain ⟨D, hD, hcount⟩ := count hinf
    let c : ℝ := Real.log (D + 3 : ℕ)
    have hc : 0 ≤ c := Real.log_natCast_nonneg _
    let B : ℕ → ℝ := fun m => (c * (m + 1)) * (2 + c * (m + 1)) * Real.exp (-s) ^ m
    have hr : ‖Real.exp (-s)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
    have hB : Summable B := by
      have a0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
      have a1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
      have a2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
      refine (((a0.mul_left (2 * c + c ^ 2)).add (a1.mul_left (2 * c + 2 * c ^ 2))).add (a2.mul_left (c ^ 2))).congr
        fun m => ?_
      simp only [B]; ring
    have hB0 : ∀ m, 0 ≤ B m := fun m => by positivity
    refine summable_of_sum_le ht0 (c := ∑' m, B m) fun u => ?_
    rw [← sum_fiberwise_of_maps_to (t := u.image fun p : Nat.Primes => orbitSize φ α p)
      (fun p hp => mem_image_of_mem _ hp)]
    refine le_trans (sum_le_sum fun m _ => ?_) (hB.sum_le_tsum _ fun m _ => hB0 m)
    set v := u.filter fun p : Nat.Primes => orbitSize φ α p = m with hv
    by_cases hv0 : v = ∅
    · rw [hv0, sum_empty]; exact hB0 m
    obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hv0
    have hm1 : 1 ≤ m := by
      have := size_pos φ α q
      rw [(mem_filter.mp hq).2] at this
      exact this
    have hK : v.card ≤ (D + 3) ^ (m + 1) :=
      (hcount m v fun p hp => (mem_filter.mp hp).2).trans (Nat.pow_le_pow_left (by omega) _)
    have hK3 : 3 ≤ (D + 3) ^ (m + 1) := (by omega : 3 ≤ D + 3).trans (Nat.le_self_pow (by omega) _)
    have hsl := sum_log_div v _ hK3 hK
    have hlk : Real.log (((D + 3) ^ (m + 1) : ℕ) : ℝ) = c * (m + 1) := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast [c]; ring
    rw [hlk] at hsl
    have he : Real.exp (-(s * (m : ℝ) ^ l)) ≤ Real.exp (-s) ^ m := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ l := by
        simpa using Real.rpow_le_rpow_of_exponent_le h1 hl
      nlinarith
    calc ∑ p ∈ v, t p = (∑ p ∈ v, Real.log (p : ℕ) / (p : ℕ)) * Real.exp (-(s * (m : ℝ) ^ l)) := by
          rw [sum_mul]
          refine sum_congr rfl fun p hp => ?_
          simp only [t]
          rw [(mem_filter.mp hp).2, Real.exp_neg, ← div_div, div_eq_mul_inv]
      _ ≤ (c * (m + 1)) * (2 + c * (m + 1)) * Real.exp (-s) ^ m := by
          refine mul_le_mul hsl he (Real.exp_pos _).le (by positivity)
