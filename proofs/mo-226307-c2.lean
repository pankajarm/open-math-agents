import OMAStatements.S_mo_226307_c2
import Mathlib

open Filter Topology OMA.S_mo_226307_c2

namespace P226307

lemma lt_pow_of_le {p n k : ℕ} (hp : 2 ≤ p) (hk : n ≤ k) : n < p ^ k := by
  calc n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ p ^ n := Nat.pow_le_pow_left hp n
    _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk

lemma omega_eq (p n : ℕ) (hp : p.Prime) :
    omega p n = ∑ k ∈ Finset.range n, n / ((p - 1) * p ^ k) := by
  unfold omega
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  by_contra hkn
  apply hk
  have hkn' : n ≤ k := by simpa using hkn
  apply Nat.div_eq_of_lt
  have h1 := lt_pow_of_le hp.two_le hkn'
  have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
  calc n < p ^ k := h1
    _ = 1 * p ^ k := (one_mul _).symm
    _ ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ h2

lemma padic_eq (p n : ℕ) (hp : p.Prime) :
    padicValNat p (n.factorial) = ∑ k ∈ Finset.range n, n / p ^ (k + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_factorial (Nat.lt_succ_of_le (Nat.log_le_self p n)),
    Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

/-- the primes up to `n + 1` -/
def F (n : ℕ) : Finset ℕ := (Finset.range (n + 2)).filter Nat.Prime

def sP (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 2)).subtype Nat.Prime

lemma mem_sP (n : ℕ) (p : Nat.Primes) : p ∈ sP n ↔ (p : ℕ) < n + 2 := by
  exact (Finset.mem_subtype (p := Nat.Prime) (s := Finset.range (n + 2)) (a := p)).trans
    Finset.mem_range

lemma sum_sP (n : ℕ) (f : ℕ → ℝ) : ∑ p ∈ sP n, f (p : ℕ) = ∑ q ∈ F n, f q := by
  unfold sP F
  exact Finset.sum_subtype_eq_sum_filter f

lemma div_zero_of_big (p n k : ℕ) (hp : p.Prime) (h : n + 2 ≤ p) : n / ((p - 1) * p ^ k) = 0 := by
  apply Nat.div_eq_of_lt
  have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
  calc n < p - 1 := by omega
    _ = (p - 1) * 1 := (mul_one _).symm
    _ ≤ (p - 1) * p ^ k := Nat.mul_le_mul_left _ h1

lemma omega_zero (p n : ℕ) (hp : p.Prime) (h : n + 2 ≤ p) : omega p n = 0 := by
  rw [omega_eq p n hp]
  exact Finset.sum_eq_zero (fun k _ => div_zero_of_big p n k hp h)

lemma primeFactorial_eq (n : ℕ) : primeFactorial n = ∏ p ∈ sP n, (p : ℕ) ^ omega p n := by
  unfold primeFactorial
  apply finprod_eq_prod_of_mulSupport_subset
  intro p hp
  rw [Function.mem_mulSupport] at hp
  rw [Finset.mem_coe, mem_sP]
  by_contra hlt
  apply hp
  rw [omega_zero p n p.2 (by omega), pow_zero]

lemma log_PF (n : ℕ) :
    Real.log (primeFactorial n : ℝ) = ∑ q ∈ F n, (omega q n : ℝ) * Real.log (q : ℝ) := by
  rw [primeFactorial_eq, Nat.cast_prod, Real.log_prod]
  · rw [← sum_sP n (fun q => (omega q n : ℝ) * Real.log (q : ℝ))]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Nat.cast_pow, Real.log_pow]
  · intro p _
    have := p.2.pos
    positivity

lemma primeFactorial_pos (n : ℕ) : 0 < primeFactorial n := by
  rw [primeFactorial_eq]
  exact Finset.prod_pos (fun p _ => pow_pos p.2.pos _)

lemma log_fact (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ q ∈ F n, (padicValNat q n.factorial : ℝ) * Real.log (q : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hsub : (n.factorial).factorization.support ⊆ F n := by
    intro q hq
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hq
    have hle : q ≤ n := (hq.1.dvd_factorial).1 hq.2.1
    simp only [F, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hq.1⟩
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun q hq => ?_)
    simp only [F, Finset.mem_filter, Finset.mem_range] at hq
    rw [Nat.factorization_def _ hq.2]
  · intro q _ hq
    rw [Finsupp.notMem_support_iff] at hq
    rw [hq]; simp

lemma two_le_cast (p : Nat.Primes) : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by
  exact_mod_cast p.2.two_le

lemma cTerm_nonneg (p : Nat.Primes) : 0 ≤ cTerm p := by
  unfold cTerm
  exact div_nonneg (Real.log_nonneg (by linarith [two_le_cast p])) (sq_nonneg _)

/-- floor bounds for natural division -/
lemma div_lt_cast_add_one (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
  have h := Nat.lt_mul_div_succ n hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_lt_iff₀ hd']
  have : (n : ℝ) < (d : ℝ) * (((n / d : ℕ) : ℝ) + 1) := by exact_mod_cast h
  linarith

lemma tendsto_natdiv (d : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / n) atTop (𝓝 (1 / (d : ℝ))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Tendsto (fun n : ℕ => 1 / (d : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
    simpa using (tendsto_const_nhds (x := 1 / (d : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := div_lt_cast_add_one n d hd
    rw [le_div_iff₀ hn']
    have e : (1 / (d : ℝ) - 1 / (n : ℝ)) * n = (n : ℝ) / d - 1 := by
      field_simp
    rw [e]; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    have : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
    have e : 1 / (d : ℝ) * n = (n : ℝ) / d := by field_simp
    rw [e]; exact this

/-- difference of the two floors -/
noncomputable def Dn (n q k : ℕ) : ℝ := ((n / ((q - 1) * q ^ k) : ℕ) : ℝ) - ((n / q ^ (k + 1) : ℕ) : ℝ)

lemma den_le (q k : ℕ) : (q - 1) * q ^ k ≤ q ^ (k + 1) := by
  rw [pow_succ, mul_comm (q ^ k) q]
  exact Nat.mul_le_mul_right _ (Nat.sub_le q 1)

lemma den_pos (q k : ℕ) (hq : q.Prime) : 0 < (q - 1) * q ^ k :=
  Nat.mul_pos (by have := hq.two_le; omega) (pow_pos hq.pos _)

lemma Dn_nonneg (n q k : ℕ) (hq : q.Prime) : 0 ≤ Dn n q k := by
  unfold Dn
  rw [sub_nonneg]
  exact_mod_cast Nat.div_le_div_left (den_le q k) (den_pos q k hq)

lemma Dn_zero (n q k : ℕ) (h : n < (q - 1) * q ^ k) : Dn n q k = 0 := by
  unfold Dn
  rw [Nat.div_eq_of_lt h, Nat.div_eq_of_lt (lt_of_lt_of_le h (den_le q k))]
  simp

lemma cast_den (q k : ℕ) (hq : q.Prime) :
    (((q - 1) * q ^ k : ℕ) : ℝ) = ((q : ℝ) - 1) * (q : ℝ) ^ k := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq.one_le, Nat.cast_one]

lemma Dn_le (n q k : ℕ) (hq : q.Prime) :
    Dn n q k ≤ (n : ℝ) / (((q : ℝ) - 1) * (q : ℝ) ^ (k + 1)) + 1 := by
  unfold Dn
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have h1 : ((n / ((q - 1) * q ^ k) : ℕ) : ℝ) ≤ (n : ℝ) / (((q - 1) * q ^ k : ℕ) : ℝ) :=
    Nat.cast_div_le
  have h2 := div_lt_cast_add_one n (q ^ (k + 1)) (pow_pos hq.pos _)
  rw [cast_den q k hq] at h1
  rw [Nat.cast_pow] at h2
  have e : (n : ℝ) / (((q : ℝ) - 1) * (q : ℝ) ^ k) - (n : ℝ) / (q : ℝ) ^ (k + 1) =
      (n : ℝ) / (((q : ℝ) - 1) * (q : ℝ) ^ (k + 1)) := by
    have h3 : (q : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (q : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

lemma ratio_le {n M D : ℝ} (hM : 0 < M) (hMn : M ≤ n) (hD : D ≤ n / M + 1) : D / n ≤ 2 / M := by
  have hn : 0 < n := lt_of_lt_of_le hM hMn
  rw [div_le_div_iff₀ hn hM]
  have h1 : D * M ≤ (n / M + 1) * M := mul_le_mul_of_nonneg_right hD hM.le
  have e : (n / M + 1) * M = n + M := by field_simp
  linarith

noncomputable def T' (n q k : ℕ) : ℝ :=
  if k = 0 ∧ n < (q - 1) * q then 0 else Real.log (q : ℝ) * Dn n q k / n

noncomputable def R' (n q k : ℕ) : ℝ :=
  if k = 0 ∧ n < (q - 1) * q then Real.log (q : ℝ) * Dn n q k / n else 0

noncomputable def T (n : ℕ) (x : Nat.Primes × ℕ) : ℝ := T' n x.1 x.2

noncomputable def bnd (x : Nat.Primes × ℕ) : ℝ := 4 * cTerm x.1 * (1 / 2 : ℝ) ^ x.2

lemma bnd_nonneg (x : Nat.Primes × ℕ) : 0 ≤ bnd x := by
  unfold bnd
  have := cTerm_nonneg x.1
  positivity

lemma Dn_ratio (n q k : ℕ) (hq : q.Prime) (hn : (q - 1) * q ^ k ≤ n)
    (hbig : ¬ (k = 0 ∧ n < (q - 1) * q)) :
    Dn n q k / n ≤ 4 / (((q : ℝ) - 1) ^ 2 * 2 ^ k) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hD := Dn_le n q k hq
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hn' : (q - 1) * q ≤ n := by
      by_contra h
      exact hbig ⟨rfl, by omega⟩
    have hM : ((q : ℝ) - 1) * q ≤ n := by
      have : (((q - 1) * q : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
      rwa [Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one] at this
    have hMpos : 0 < ((q : ℝ) - 1) * q := by nlinarith
    have h1 : Dn n q 0 / n ≤ 2 / (((q : ℝ) - 1) * q) := by
      apply ratio_le hMpos hM
      simpa using hD
    refine h1.trans ?_
    have hq1 : 0 < (q : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ hMpos (mul_pos (pow_pos hq1 2) (by positivity))]
    nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hM : ((q : ℝ) - 1) * (q : ℝ) ^ (j + 1) ≤ n := by
      have : (((q - 1) * q ^ (j + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      rwa [cast_den q (j + 1) hq] at this
    have hP : 0 < (q : ℝ) ^ (j + 1) := by positivity
    have hMpos : 0 < ((q : ℝ) - 1) * (q : ℝ) ^ (j + 1) := by nlinarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : Dn n q (j + 1) / n ≤ 2 / (((q : ℝ) - 1) * (q : ℝ) ^ (j + 1)) := by
      apply ratio_le hMpos hM
      refine hD.trans ?_
      have : (n : ℝ) / (((q : ℝ) - 1) * (q : ℝ) ^ (j + 1 + 1)) ≤
          (n : ℝ) / (((q : ℝ) - 1) * (q : ℝ) ^ (j + 1)) := by
        apply div_le_div_of_nonneg_left hn0 hMpos
        have : (q : ℝ) ^ (j + 1) ≤ (q : ℝ) ^ (j + 1 + 1) := by
          rw [pow_succ (q : ℝ) (j + 1)]
          nlinarith
        nlinarith
      linarith
    refine h1.trans ?_
    have h2j : (2 : ℝ) ^ j ≤ (q : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) hq2 j
    have h2pos : (0 : ℝ) < 2 ^ j := by positivity
    have hq1 : 0 < (q : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ hMpos (mul_pos (pow_pos hq1 2) (by positivity))]
    have e1 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    have e2 : (q : ℝ) ^ (j + 1) = q * (q : ℝ) ^ j := by ring
    rw [e1, e2]
    have h3 : ((q : ℝ) - 1) * 2 ^ j ≤ (q : ℝ) * (q : ℝ) ^ j := by
      apply mul_le_mul (by linarith) h2j h2pos.le (by linarith)
    have h4 : 0 ≤ (q : ℝ) - 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]

lemma T_nonneg (n : ℕ) (x : Nat.Primes × ℕ) : 0 ≤ T n x := by
  unfold T T'
  split_ifs
  · exact le_rfl
  · have h1 := Dn_nonneg n x.1 x.2 x.1.2
    have h2 : 0 ≤ Real.log ((x.1 : ℕ) : ℝ) := Real.log_nonneg (by linarith [two_le_cast x.1])
    positivity

lemma T_bound (n : ℕ) (x : Nat.Primes × ℕ) : ‖T n x‖ ≤ bnd x := by
  rw [Real.norm_of_nonneg (T_nonneg n x)]
  unfold T T'
  split_ifs with hbig
  · exact bnd_nonneg x
  · by_cases hz : n < ((x.1 : ℕ) - 1) * (x.1 : ℕ) ^ x.2
    · rw [Dn_zero n x.1 x.2 hz]
      simpa using bnd_nonneg x
    · have hr := Dn_ratio n x.1 x.2 x.1.2 (not_lt.1 hz) hbig
      have h2 : 0 ≤ Real.log ((x.1 : ℕ) : ℝ) := Real.log_nonneg (by linarith [two_le_cast x.1])
      have h3 := mul_le_mul_of_nonneg_left hr h2
      have e : Real.log ((x.1 : ℕ) : ℝ) * (4 / ((((x.1 : ℕ) : ℝ) - 1) ^ 2 * 2 ^ x.2)) = bnd x := by
        unfold bnd cTerm
        rw [one_div, inv_pow]
        have h5 : (((x.1 : ℕ) : ℝ) - 1) ≠ 0 := by linarith [two_le_cast x.1]
        field_simp
      rw [← e, mul_div_assoc]
      exact h3

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

lemma cTerm_le (p : Nat.Primes) : cTerm p ≤ 8 * ((((p : ℕ) : ℝ)) ^ (3 / 2 : ℝ))⁻¹ := by
  have h2 := two_le_cast p
  set x : ℝ := ((p : ℕ) : ℝ) with hx
  have hx0 : 0 < x := by linarith
  have hs : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0,
      Real.rpow_one]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hsp : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hl := log_le_two_sqrt hx0
  unfold cTerm
  rw [hs, ← hx, ← div_eq_mul_inv, div_le_div_iff₀ (by nlinarith) (by positivity)]
  have h3 : Real.log x * (x * Real.sqrt x) ≤ 2 * Real.sqrt x * (x * Real.sqrt x) :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  have h4 : 2 * Real.sqrt x * (x * Real.sqrt x) = 2 * x * x := by
    calc 2 * Real.sqrt x * (x * Real.sqrt x) = 2 * x * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 2 * x * x := by rw [hsq]
  nlinarith

lemma summable_cTerm : Summable cTerm := by
  have h : Summable (fun n : ℕ => 8 * (((n : ℝ)) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.2 (by norm_num)).mul_left 8
  have h' := h.comp_injective
    (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => (p : ℕ)))
  exact Summable.of_nonneg_of_le cTerm_nonneg cTerm_le h'

noncomputable def Lim (x : Nat.Primes × ℕ) : ℝ :=
  Real.log ((x.1 : ℕ) : ℝ) *
    (1 / ((((x.1 : ℕ) - 1) * (x.1 : ℕ) ^ x.2 : ℕ) : ℝ) - 1 / ((((x.1 : ℕ)) ^ (x.2 + 1) : ℕ) : ℝ))

lemma T_tendsto (x : Nat.Primes × ℕ) : Tendsto (fun n => T n x) atTop (𝓝 (Lim x)) := by
  have h1 := tendsto_natdiv _ (den_pos x.1 x.2 x.1.2)
  have h2 := tendsto_natdiv ((x.1 : ℕ) ^ (x.2 + 1)) (pow_pos x.1.2.pos _)
  have h3 := (h1.sub h2).const_mul (Real.log ((x.1 : ℕ) : ℝ))
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (((x.1 : ℕ) - 1) * (x.1 : ℕ))] with n hn
  unfold T T'
  rw [if_neg (fun h => absurd h.2 (not_lt.2 hn))]
  unfold Dn
  ring

lemma Lim_eq (p : Nat.Primes) (k : ℕ) :
    Lim (p, k) = cTerm p * ((((p : ℕ) : ℝ) - 1) / ((p : ℕ) : ℝ)) * (1 / ((p : ℕ) : ℝ)) ^ k := by
  have h2 := two_le_cast p
  unfold Lim cTerm
  dsimp only
  rw [cast_den (p : ℕ) k p.2, Nat.cast_pow, one_div_pow]
  have h3 : (((p : ℕ) : ℝ) - 1) ≠ 0 := by linarith
  have h4 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma Lim_hasSum (p : Nat.Primes) : HasSum (fun k : ℕ => Lim (p, k)) (cTerm p) := by
  have h2 := two_le_cast p
  have hr0 : (0 : ℝ) ≤ 1 / ((p : ℕ) : ℝ) := by positivity
  have hr1 : 1 / ((p : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
    (cTerm p * ((((p : ℕ) : ℝ) - 1) / ((p : ℕ) : ℝ)))
  have e : cTerm p * ((((p : ℕ) : ℝ) - 1) / ((p : ℕ) : ℝ)) * (1 - 1 / ((p : ℕ) : ℝ))⁻¹ =
      cTerm p := by
    have h3 : (((p : ℕ) : ℝ) - 1) ≠ 0 := by linarith
    have h4 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
    field_simp
  rw [e] at h
  have hf : (fun k : ℕ => Lim (p, k)) =
      fun k => cTerm p * ((((p : ℕ) : ℝ) - 1) / ((p : ℕ) : ℝ)) * (1 / ((p : ℕ) : ℝ)) ^ k :=
    funext (Lim_eq p)
  rw [hf]
  exact h

lemma summable_bnd : Summable bnd := by
  have h1 : Summable (fun p : Nat.Primes => 4 * cTerm p) := summable_cTerm.mul_left 4
  have h2 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) := summable_geometric_two
  exact Summable.mul_of_nonneg h1 h2 (fun p => by have := cTerm_nonneg p; positivity)
    (fun k => by positivity)

lemma Lim_bound (x : Nat.Primes × ℕ) : ‖Lim x‖ ≤ bnd x :=
  le_of_tendsto (tendsto_norm.comp (T_tendsto x)) (Eventually.of_forall (fun n => T_bound n x))

lemma summable_Lim : Summable Lim := Summable.of_norm_bounded summable_bnd Lim_bound

lemma tsum_Lim : ∑' x, Lim x = C := by
  have h := summable_Lim.hasSum.prod_fiberwise (fun p => Lim_hasSum p)
  exact (h.tsum_eq).symm

lemma tannery : Tendsto (fun n => ∑' x, T n x) atTop (𝓝 C) := by
  rw [← tsum_Lim]
  exact tendsto_tsum_of_dominated_convergence summable_bnd T_tendsto
    (Eventually.of_forall (fun n x => T_bound n x))

lemma stirling_lite :
    Tendsto (fun n : ℕ => Real.log (n.factorial : ℝ) / n - Real.log n) atTop (𝓝 (-1)) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / (n : ℝ)) atTop (𝓝 0) :=
    h1.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop (1 / 2) 0 1 (by norm_num)
    have g : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    refine (h.comp g).congr (fun n => ?_)
    simp only [Function.comp_apply, pow_one, add_zero]
    congr 1
    ring
  have h4 := (h2.add (h3.const_mul (1 / 2))).add_const (-1)
  have e0 : (0 : ℝ) + 1 / 2 * 0 + -1 = -1 := by norm_num
  rw [e0] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hf := Stirling.log_stirlingSeq_formula n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_div hn'.ne' (Real.exp_pos 1).ne', Real.log_exp] at hf
  rw [hf]
  field_simp
  ring

lemma tele (f : ℕ → ℝ) (a : ℕ) :
    ∀ m : ℕ, ∑ q ∈ Finset.Ico (a + 1) (a + 1 + m), (f (q - 1) - f q) = f a - f (a + m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    have e1 : a + 1 + m - 1 = a + m := by omega
    have e2 : a + 1 + m = a + (m + 1) := by omega
    rw [e1, e2]
    ring

noncomputable def Rsum (n : ℕ) : ℝ := ∑ q ∈ F n, R' n q 0

lemma log_nat_nonneg (q : ℕ) : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q

lemma R'_nonneg (n q : ℕ) (hq : q.Prime) : 0 ≤ R' n q 0 := by
  unfold R'
  split_ifs
  · have h1 := Dn_nonneg n q 0 hq
    have h2 := log_nat_nonneg q
    positivity
  · exact le_rfl

lemma Dn_zero_eq (n q : ℕ) : Dn n q 0 = ((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ) := by
  unfold Dn; simp

lemma Rsum_nonneg (n : ℕ) : 0 ≤ Rsum n :=
  Finset.sum_nonneg (fun q hq => R'_nonneg n q
    (by simp only [F, Finset.mem_filter] at hq; exact hq.2))

lemma Rsum_le (n : ℕ) (hn : 1 ≤ n) :
    Rsum n ≤ Real.log ((n : ℝ) + 1) / (Nat.sqrt n : ℝ) := by
  have hY1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.2 hn
  have hYn : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  have hY : (0 : ℝ) < (Nat.sqrt n : ℝ) := by exact_mod_cast hY1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hterm : ∀ q ∈ F n, R' n q 0 ≤ Real.log ((n : ℝ) + 1) / n *
      (if Nat.sqrt n + 1 ≤ q then (((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) else 0) := by
    intro q hq
    simp only [F, Finset.mem_filter, Finset.mem_range] at hq
    have hD := Dn_nonneg n q 0 hq.2
    rw [Dn_zero_eq] at hD
    unfold R'
    split_ifs with h1 h2 h2
    · rw [Dn_zero_eq]
      have hlq : Real.log (q : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
        apply Real.log_le_log (by exact_mod_cast hq.2.pos)
        have : q ≤ n + 1 := by omega
        exact_mod_cast this
      calc Real.log (q : ℝ) * (((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) / n
          = Real.log (q : ℝ) / n * (((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) := by ring
        _ ≤ Real.log ((n : ℝ) + 1) / n * (((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlq hn'.le) hD
    · exfalso
      apply h2
      have h3 : n < q * q := lt_of_lt_of_le h1.2 (Nat.mul_le_mul_right q (Nat.sub_le q 1))
      have h4 := Nat.sqrt_lt.2 h3
      omega
    · positivity
    · simp
  have h1 : Rsum n ≤ ∑ q ∈ F n, Real.log ((n : ℝ) + 1) / n *
      (if Nat.sqrt n + 1 ≤ q then (((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) else 0) :=
    Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at h1
  have h2 : ∑ q ∈ F n,
      (if Nat.sqrt n + 1 ≤ q then (((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) else 0) ≤
      ∑ q ∈ Finset.Ico (Nat.sqrt n + 1) (n + 2),
        (((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [F, Finset.mem_filter, Finset.mem_range] at hq
      simp only [Finset.mem_Ico]
      omega
    · intro q hq _
      simp only [Finset.mem_Ico] at hq
      rw [sub_nonneg]
      exact_mod_cast Nat.div_le_div_left (Nat.sub_le q 1) (by omega)
  have h3 : ∑ q ∈ Finset.Ico (Nat.sqrt n + 1) (n + 2),
      (((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) =
      ((n / Nat.sqrt n : ℕ) : ℝ) - ((n / (n + 1) : ℕ) : ℝ) := by
    have h := tele (fun v => ((n / v : ℕ) : ℝ)) (Nat.sqrt n) (n + 1 - Nat.sqrt n)
    have e : Nat.sqrt n + 1 + (n + 1 - Nat.sqrt n) = n + 2 := by omega
    have e' : Nat.sqrt n + (n + 1 - Nat.sqrt n) = n + 1 := by omega
    rw [e, e'] at h
    exact h
  have h4 : ((n / (n + 1) : ℕ) : ℝ) = 0 := by
    rw [Nat.div_eq_of_lt (by omega)]; simp
  have h5 : ((n / Nat.sqrt n : ℕ) : ℝ) ≤ (n : ℝ) / (Nat.sqrt n : ℝ) := Nat.cast_div_le
  calc Rsum n ≤ Real.log ((n : ℝ) + 1) / n * ∑ q ∈ F n,
        (if Nat.sqrt n + 1 ≤ q then (((n / (q - 1) : ℕ) : ℝ) - ((n / q : ℕ) : ℝ)) else 0) := h1
    _ ≤ Real.log ((n : ℝ) + 1) / n * ((n : ℝ) / (Nat.sqrt n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = Real.log ((n : ℝ) + 1) / (Nat.sqrt n : ℝ) := by field_simp

lemma tendsto_sqrt : Tendsto (fun n : ℕ => ((Nat.sqrt n : ℕ) : ℝ) + 1) atTop atTop := by
  have h : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b * b, fun a ha => Nat.le_sqrt.2 ha⟩
  exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp h)

lemma Rsum_tendsto : Tendsto Rsum atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp tendsto_sqrt
  have h' := h.const_mul 2
  rw [mul_zero] at h'
  refine squeeze_zero' (Eventually.of_forall Rsum_nonneg) ?_ h'
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (Rsum_le n hn).trans ?_
  simp only [Function.comp_apply, pow_one]
  have hY1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.2 hn
  have hY : (0 : ℝ) < (Nat.sqrt n : ℝ) := by exact_mod_cast hY1
  have e : (1 : ℝ) * ((Nat.sqrt n : ℝ) + 1) + -1 = (Nat.sqrt n : ℝ) := by ring
  rw [e]
  have hlt : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hlog : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log ((Nat.sqrt n : ℝ) + 1) := by
    have h1 : ((n : ℝ) + 1) ≤ ((Nat.sqrt n : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    exact h2
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hlog hY.le

lemma sumT (n : ℕ) : ∑' x, T n x = ∑ q ∈ F n, ∑ k ∈ Finset.range n, T' n q k := by
  have h : ∑' x, T n x = ∑ x ∈ sP n ×ˢ Finset.range n, T n x := by
    apply tsum_eq_sum
    intro x hx
    rw [Finset.mem_product, mem_sP, Finset.mem_range] at hx
    unfold T T'
    split_ifs
    · rfl
    · have h0 : Dn n x.1 x.2 = 0 := by
        apply Dn_zero
        by_cases h1 : (x.1 : ℕ) < n + 2
        · have h2 : n ≤ x.2 := by
            by_contra h; exact hx ⟨h1, by omega⟩
          have h3 := lt_pow_of_le x.1.2.two_le h2
          calc n < (x.1 : ℕ) ^ x.2 := h3
            _ = 1 * (x.1 : ℕ) ^ x.2 := (one_mul _).symm
            _ ≤ ((x.1 : ℕ) - 1) * (x.1 : ℕ) ^ x.2 :=
              Nat.mul_le_mul_right _ (by have := x.1.2.two_le; omega)
        · calc n < (x.1 : ℕ) - 1 := by omega
            _ = ((x.1 : ℕ) - 1) * 1 := (mul_one _).symm
            _ ≤ ((x.1 : ℕ) - 1) * (x.1 : ℕ) ^ x.2 :=
              Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ x.1.2.pos)
      rw [h0]; simp
  rw [h, Finset.sum_product]
  exact sum_sP n (fun q => ∑ k ∈ Finset.range n, T' n q k)

lemma key (n : ℕ) (hn : 1 ≤ n) :
    I n = ∑' x, T n x + Rsum n + (Real.log (n.factorial : ℝ) / n - Real.log n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hPF : (0 : ℝ) < primeFactorial n := by exact_mod_cast primeFactorial_pos n
  have hI : I n = Real.log (primeFactorial n : ℝ) / n - Real.log n := by
    unfold I
    rw [Real.log_div hPF.ne' (by positivity), Real.log_pow]
    field_simp
  have hq : ∀ q ∈ F n, ∑ k ∈ Finset.range n, T' n q k + R' n q 0 =
      ((omega q n : ℝ) - (padicValNat q n.factorial : ℝ)) * Real.log (q : ℝ) / n := by
    intro q hq
    simp only [F, Finset.mem_filter, Finset.mem_range] at hq
    rw [omega_eq q n hq.2, padic_eq q n hq.2, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    have h1 : ∀ k ∈ Finset.range n,
        T' n q k = Real.log (q : ℝ) * Dn n q k / n - R' n q k := by
      intro k _
      unfold T' R'
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have h2 : ∑ k ∈ Finset.range n, R' n q k = R' n q 0 := by
      apply Finset.sum_eq_single 0
      · intro k _ hk
        unfold R'
        rw [if_neg (fun h => hk h.1)]
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    rw [h2, sub_add_cancel, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold Dn
    ring
  have hlog : ∑ q ∈ F n, ((omega q n : ℝ) - (padicValNat q n.factorial : ℝ)) * Real.log (q : ℝ)
      = Real.log (primeFactorial n : ℝ) - Real.log (n.factorial : ℝ) := by
    rw [log_PF, log_fact, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun q _ => by ring)
  rw [hI, sumT, Rsum, ← Finset.sum_add_distrib, Finset.sum_congr rfl hq, ← Finset.sum_div, hlog]
  ring

lemma floor_zero_of_big (n : ℕ) (p : Nat.Primes) (h : n + 2 ≤ (p : ℕ)) :
    ⌊(n : ℝ) / (((p : ℕ) : ℝ) - 1) + (n : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2⌋ = 0 := by
  have hp : ((n : ℝ) + 2) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set m : ℝ := ((p : ℕ) : ℝ) - 1 with hm
  have hm1 : (n : ℝ) + 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  rw [Int.floor_eq_zero_iff]
  constructor
  · positivity
  · have e : (n : ℝ) / m + (n : ℝ) / m ^ 2 = ((n : ℝ) * m + n) / m ^ 2 := by field_simp
    rw [e, div_lt_one (by positivity)]
    nlinarith

lemma hTerm_zero (n : ℕ) (p : Nat.Primes) (h : n + 2 ≤ (p : ℕ)) : hTerm n p = 0 := by
  unfold hTerm
  rw [floor_zero_of_big n p h]; simp

lemma hTerm_support (n : ℕ) : (Function.support (hTerm n)).Finite := by
  apply (sP n).finite_toSet.subset
  intro p hp
  rw [Function.mem_support] at hp
  rw [Finset.mem_coe, mem_sP]
  by_contra hlt
  exact hp (hTerm_zero n p (by omega))

lemma hTerm_split (n : ℕ) : ∑ᶠ p : Nat.Primes, hTerm n p =
    (∑ᶠ p : Nat.Primes, if (p : ℕ) ≤ n then hTerm n p else 0) +
      ∑ᶠ p : Nat.Primes, if n < (p : ℕ) then hTerm n p else 0 := by
  have h1 : (Function.support
      fun p : Nat.Primes => if (p : ℕ) ≤ n then hTerm n p else 0).Finite := by
    apply (hTerm_support n).subset
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    apply hp
    rw [h0]; simp
  have h2 : (Function.support
      fun p : Nat.Primes => if n < (p : ℕ) then hTerm n p else 0).Finite := by
    apply (hTerm_support n).subset
    intro p hp
    rw [Function.mem_support] at hp ⊢
    intro h0
    apply hp
    rw [h0]; simp
  rw [← finsum_add_distrib h1 h2]
  apply finsum_congr
  intro p
  by_cases h : (p : ℕ) ≤ n
  · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
  · rw [if_neg h, if_pos (not_le.1 h), zero_add]

lemma hTerm_nonneg (n : ℕ) (p : Nat.Primes) : 0 ≤ hTerm n p := by
  unfold hTerm
  have h2 := two_le_cast p
  apply mul_nonneg (Real.log_nonneg (by linarith))
  have h3 : (0 : ℤ) ≤ ⌊(n : ℝ) / (((p : ℕ) : ℝ) - 1) + (n : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2⌋ := by
    apply Int.floor_nonneg.2
    have h4 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) - 1 := by linarith
    positivity
  exact_mod_cast h3

lemma S_bound (n : ℕ) (hn : 1 ≤ n) : 0 ≤ S n ∧ S n ≤ 2 * (Real.log ((n : ℝ) + 1) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hc : 0 ≤ 2 * Real.log ((n : ℝ) + 1) := by positivity
  have hfin : ∑ᶠ p : Nat.Primes, (if n < (p : ℕ) then hTerm n p else 0) =
      ∑ p ∈ sP n, (if n < (p : ℕ) then hTerm n p else 0) := by
    apply finsum_eq_sum_of_support_subset
    intro p hp
    rw [Function.mem_support] at hp
    rw [Finset.mem_coe, mem_sP]
    by_contra hlt
    apply hp
    rw [hTerm_zero n p (by omega)]; simp
  have hterm_nonneg : ∀ p ∈ sP n, 0 ≤ (if n < (p : ℕ) then hTerm n p else 0) := by
    intro p _
    split_ifs
    · exact hTerm_nonneg n p
    · exact le_rfl
  have hterm_le : ∀ p ∈ sP n, (if n < (p : ℕ) then hTerm n p else 0) ≤
      (fun q : ℕ => if q = n + 1 then 2 * Real.log ((n : ℝ) + 1) else 0) (p : ℕ) := by
    intro p hp
    rw [mem_sP] at hp
    dsimp only
    split_ifs with h1 h2 h2
    · unfold hTerm
      have hpn : ((p : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast h2
      rw [hpn]
      have hx : (n : ℝ) / ((n : ℝ) + 1 - 1) + (n : ℝ) / ((n : ℝ) + 1 - 1) ^ 2 ≤ 2 := by
        have e : (n : ℝ) + 1 - 1 = n := by ring
        rw [e]
        have e2 : (n : ℝ) / n + (n : ℝ) / (n : ℝ) ^ 2 = 1 + 1 / n := by field_simp
        rw [e2]
        have h3 : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn']; exact_mod_cast hn
        linarith
      have hfl := Int.floor_le ((n : ℝ) / ((n : ℝ) + 1 - 1) + (n : ℝ) / ((n : ℝ) + 1 - 1) ^ 2)
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (hfl.trans hx) hl
    · exfalso; omega
    · exact hc
    · exact le_rfl
  have hsum : ∑ p ∈ sP n, (if n < (p : ℕ) then hTerm n p else 0) ≤
      2 * Real.log ((n : ℝ) + 1) := by
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [sum_sP n (fun q : ℕ => if q = n + 1 then 2 * Real.log ((n : ℝ) + 1) else 0),
      Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact hc
  unfold S
  rw [hfin]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg hterm_nonneg)
  · calc 1 / (n : ℝ) * ∑ p ∈ sP n, (if n < (p : ℕ) then hTerm n p else 0)
        ≤ 1 / (n : ℝ) * (2 * Real.log ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * (Real.log ((n : ℝ) + 1) / n) := by ring

lemma S_tendsto : Tendsto S atTop (𝓝 0) := by
  have g : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp g).const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with n hn using (S_bound n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine (S_bound n hn).2.trans (le_of_eq ?_)
    simp only [Function.comp_apply, pow_one]
    have e : (1 : ℝ) * ((n : ℝ) + 1) + -1 = n := by ring
    rw [e]

lemma I_tendsto : Tendsto I atTop (𝓝 (C - 1)) := by
  have h := (tannery.add Rsum_tendsto).add stirling_lite
  have e : C + 0 + -1 = C - 1 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (key n hn).symm

end P226307

theorem OMA.solution : type_of% @OMA.S_mo_226307_c2.main := by
  refine ⟨P226307.summable_cTerm, P226307.I_tendsto, ?_,
    fun n => ⟨P226307.hTerm_support n, P226307.hTerm_split n⟩, P226307.S_tendsto⟩
  have h := Real.eulerMascheroniConstant_lt_two_thirds
  linarith
