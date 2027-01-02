import OMAStatements.S_oeis_a227051_c2
import Mathlib

/-!
Proof of the completing edition oeis-a227051-c2.
The lemmas bs, he, dc2, dc5 and the proof of parent_main are reused unchanged (namespace renamed) from
the merged proof of oeis-a227051 on upstream main by @Volkopat (PR #37343).
-/

namespace A227051c2Proof

open OMA.S_oeis_a227051_c2 PowerSeries

private lemma bs {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    (1 + t) ^ (2 * n) = ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : R) * (t ^ 2) ^ k +
      t * ∑ j ∈ Finset.range n, (t ^ 2) ^ j * (Nat.choose (2 * n) (2 * j + 1) : R) := by
  have sr (f : ℕ → R) (m : ℕ) : ∑ r ∈ Finset.range (2 * m + 1), f r =
      (∑ k ∈ Finset.range (m + 1), f (2 * k)) + ∑ j ∈ Finset.range m, f (2 * j + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (f := fun k => f (2 * k)) (m + 1), Finset.sum_range_succ (f := fun j => f (2 * j + 1)) m,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      abel
  rw [add_comm, add_pow, sr, Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

private lemma he (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ∣ ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℤ) ∧
    (2 : ℤ) ∣ ∑ j ∈ Finset.range n, (Nat.choose (2 * n) (2 * j + 1) : ℤ) := by
  have h1 := bs (1 : ℤ) n; have h2 := bs (-1 : ℤ) n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [pow_succ, pow_mul] at h1 h2; omega

private lemma dc2 (k : ℕ) : (denomCoeff k : ZMod 2) = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp [denomCoeff]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (he k hk).2
  push_cast [denomCoeff] at this ⊢; simp [show (-1 : ZMod 2) = 1 from rfl, this]

private lemma dc5 (k : ℕ) : (denomCoeff k : ZMod 5) = 2 * (-1 : ZMod 5) ^ k - 1 := by
  have h1 := bs (2 : ZMod 5) k; have h2 := bs (-2 : ZMod 5) k
  simp only [pow_mul, show (2 : ZMod 5) ^ 2 = -1 by decide, show (-2 : ZMod 5) ^ 2 = -1 by decide,
    show (1 + 2 : ZMod 5) ^ 2 = -1 by decide, show (1 + -2 : ZMod 5) ^ 2 = 1 by decide, one_pow] at h1 h2
  push_cast [denomCoeff]; linear_combination (norm := ring_nf) h2 - h1; reduce_mod_char

theorem parent_main : ∀ a : ℕ → ℤ, a 0 = 1 →
      (∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose (2 * n) (2 * k) : ℤ) * denomCoeff k * a (n - k) = 0) →
      ∀ n : ℕ, 1 ≤ n → a n ≡ 3 [ZMOD 10] := fun a ha0 harec n hn => by
  have hm2 : ∀ m : ℕ, (a m : ZMod 2) = 1 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [ha0]
      have hrec := congr_arg (Int.cast (R := ZMod 2)) (harec m hm)
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (he m hm).1
      push_cast [dc2, mul_one] at hrec h
      have e : ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ZMod 2) * ((a (m - k) : ZMod 2) - 1) = a m - 1 := by
        rw [Finset.sum_eq_single 0 (fun _ _ hk0 => by rw [ih _ (by omega), sub_self, mul_zero]) (by simp)]; simp
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hrec, h] at e; linear_combination -e
  have hm5 : ∀ m : ℕ, 1 ≤ m → (a m : ZMod 5) = 3 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have sc : ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ZMod 5) * denomCoeff k = 3 * (-1 : ZMod 5) ^ m + 1 := by
        have h1 := bs (2 : ZMod 5) m; have h2 := bs (-2 : ZMod 5) m; have h3 := bs (1 : ZMod 5) m; have h4 := bs (-1 : ZMod 5) m
        simp only [pow_mul, show (2 : ZMod 5) ^ 2 = -1 by decide, show (-2 : ZMod 5) ^ 2 = -1 by decide,
          show (1 + 2 : ZMod 5) ^ 2 = -1 by decide, show (1 + -2 : ZMod 5) ^ 2 = 1 by decide,
          show (1 + 1 : ZMod 5) ^ 2 = -1 by decide, show (1 + -1 : ZMod 5) ^ 2 = 0 by decide,
          zero_pow (by omega : m ≠ 0), neg_one_sq, one_pow, mul_one] at h1 h2 h3 h4
        simp only [dc5, mul_sub, mul_one, Finset.sum_sub_distrib, mul_left_comm _ (2 : ZMod 5), ← Finset.mul_sum]
        linear_combination (norm := ring_nf) -(h1 + h2) - 2 * (h3 + h4); reduce_mod_char
      have hrec := congr_arg (Int.cast (R := ZMod 5)) (harec m hm); push_cast at hrec
      have e : ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ZMod 5) * denomCoeff k *
          ((a (m - k) : ZMod 5) - 3) = a m - 3 - 2 * denomCoeff m := by
        rw [Finset.sum_eq_add 0 m (by omega) (fun _ hk _ => by rw [ih _ (by omega) (by simp at hk; omega), sub_self, mul_zero])
          (by simp) (by simp)]
        simp [ha0, show denomCoeff 0 = 1 by simp [denomCoeff]]; ring
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at e
      rw [hrec, sc, dc5] at e; linear_combination (norm := ring_nf) -e; reduce_mod_char
  have h2 := (ZMod.intCast_eq_intCast_iff' (a n) 1 2).1 (by simpa using hm2 n)
  have h5 := (ZMod.intCast_eq_intCast_iff' (a n) 3 5).1 (by simpa using hm5 n hn)
  unfold Int.ModEq; omega

/-! The coefficients of `cos x - sin x * sinh x`. -/

lemma sumRangeOdd (f : ℕ → ℚ) (m : ℕ) : ∑ r ∈ Finset.range (2 * m + 1), f r =
    (∑ k ∈ Finset.range (m + 1), f (2 * k)) + ∑ j ∈ Finset.range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (f := fun k => f (2 * k)) (m + 1), Finset.sum_range_succ (f := fun j => f (2 * j + 1)) m,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    abel

lemma coeff_sinhS (n : ℕ) : coeff n sinhS = if Even n then 0 else 1 / (n.factorial : ℚ) := by
  simp only [sinhS, map_smul, map_sub, coeff_rescale, coeff_exp, smul_eq_mul, Algebra.algebraMap_self,
    RingHom.id_apply]
  split_ifs with h
  · rw [h.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring

lemma coeff_sin (n : ℕ) : coeff n (sin ℚ) = if Even n then 0 else (-1 : ℚ) ^ (n / 2) / n.factorial := by
  simp [sin]

lemma coeff_cos (n : ℕ) : coeff n (cos ℚ) = if Even n then (-1 : ℚ) ^ (n / 2) / n.factorial else 0 := by
  simp [cos]

lemma even_two_mul' (k : ℕ) : Even (2 * k) := even_two_mul k
lemma not_even_two_mul_add_one (k : ℕ) : ¬ Even (2 * k + 1) := by
  rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k

lemma coeff_D_odd (k : ℕ) : coeff (2 * k + 1) (cos ℚ - sin ℚ * sinhS) = 0 := by
  rw [map_sub, coeff_cos, if_neg (not_even_two_mul_add_one k), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (sin ℚ) * coeff j sinhS)]
  rw [Finset.sum_eq_zero, sub_zero]
  intro r hr
  rw [Finset.mem_range] at hr
  rcases Nat.even_or_odd' r with ⟨t, rfl | rfl⟩
  · rw [coeff_sin, if_pos (even_two_mul' t), zero_mul]
  · rw [show 2 * k + 1 - (2 * t + 1) = 2 * (k - t) by omega, coeff_sinhS, if_pos (even_two_mul' _), mul_zero]

lemma coeff_D_even (k : ℕ) :
    coeff (2 * k) (cos ℚ - sin ℚ * sinhS) = (denomCoeff k : ℚ) / ((2 * k).factorial : ℚ) := by
  rw [map_sub, coeff_cos, if_pos (even_two_mul' k), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (sin ℚ) * coeff j sinhS)]
  rw [sumRangeOdd]
  have h0 : ∑ i ∈ Finset.range (k + 1), coeff (2 * i) (sin ℚ) * coeff (2 * k - 2 * i) sinhS = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_sin, if_pos (even_two_mul' i), zero_mul]
  rw [h0, zero_add, denomCoeff]
  push_cast
  rw [sub_div, Finset.sum_div, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [coeff_sin, if_neg (not_even_two_mul_add_one j), coeff_sinhS,
    if_neg (by rw [show 2 * k - (2 * j + 1) = 2 * (k - j - 1) + 1 by omega]; exact not_even_two_mul_add_one _),
    Nat.cast_choose ℚ (show 2 * j + 1 ≤ 2 * k by omega)]
  have : (2 * j + 1) / 2 = j := by omega
  rw [this]
  have h1 : ((2 * j + 1).factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((2 * k - (2 * j + 1)).factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-! The series `∑ a(n) x^(2n)/(2n)!` of any solution `a` of the former edition's identity is `egf`. -/

/-- The even e.g.f. with coefficients `a`. -/
noncomputable def Ea (a : ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => if Even m then (a (m / 2) : ℚ) / (m.factorial : ℚ) else 0

lemma coeff_Ea_even (a : ℕ → ℤ) (n : ℕ) : coeff (2 * n) (Ea a) = (a n : ℚ) / ((2 * n).factorial : ℚ) := by
  simp [Ea, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

lemma coeff_Ea_odd (a : ℕ → ℤ) (n : ℕ) : coeff (2 * n + 1) (Ea a) = 0 := by
  simp only [Ea, coeff_mk, if_neg (not_even_two_mul_add_one n)]

lemma D_mul_Ea (a : ℕ → ℤ) (ha0 : a 0 = 1)
    (harec : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℤ) * denomCoeff k * a (n - k) = 0) :
    (cos ℚ - sin ℚ * sinhS) * Ea a = 1 := by
  ext m
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (cos ℚ - sin ℚ * sinhS) * coeff j (Ea a)), coeff_one]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [sumRangeOdd]
    have h0 : ∑ j ∈ Finset.range n, coeff (2 * j + 1) (cos ℚ - sin ℚ * sinhS) *
        coeff (2 * n - (2 * j + 1)) (Ea a) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [coeff_D_odd, zero_mul]
    rw [h0, add_zero]
    have h1 : ∀ k ∈ Finset.range (n + 1), coeff (2 * k) (cos ℚ - sin ℚ * sinhS) * coeff (2 * n - 2 * k) (Ea a) =
        ((2 * n).factorial : ℚ)⁻¹ * ((Nat.choose (2 * n) (2 * k) : ℚ) * denomCoeff k * a (n - k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [coeff_D_even, show 2 * n - 2 * k = 2 * (n - k) by omega, coeff_Ea_even,
        Nat.cast_choose ℚ (show 2 * k ≤ 2 * n by omega), show 2 * n - 2 * k = 2 * (n - k) by omega]
      have h1 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
      have h2 : ((2 * (n - k)).factorial : ℚ) ≠ 0 := by positivity
      have h3 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0, denomCoeff]
    · have h := congrArg (Int.cast : ℤ → ℚ) (harec n hn)
      push_cast at h
      rw [h, mul_zero, if_neg (by omega)]
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    rcases Nat.even_or_odd' r with ⟨t, rfl | rfl⟩
    · rw [show 2 * n + 1 - 2 * t = 2 * (n - t) + 1 by omega, coeff_Ea_odd, mul_zero]
    · rw [coeff_D_odd, zero_mul]

lemma cc_D : constantCoeff (cos ℚ - sin ℚ * sinhS) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 from rfl, coeff_D_even]
  simp [denomCoeff]

lemma Ea_eq_egf (a : ℕ → ℤ) (ha0 : a 0 = 1)
    (harec : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℤ) * denomCoeff k * a (n - k) = 0) :
    Ea a = egf := by
  rw [egf, eq_inv_iff_mul_eq_one cc_D, mul_comm]
  exact D_mul_Ea a ha0 harec

/-! A solution of the identity, built by the recursion it forces. -/

/-- `aa 0 = 1`, `aa (n+1) = -∑_{k=0}^{n} C(2(n+1), 2(k+1)) * denomCoeff (k+1) * aa (n - k)`. -/
def aa : ℕ → ℤ
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1),
      (Nat.choose (2 * (n + 1)) (2 * (k.1 + 1)) : ℤ) * denomCoeff (k.1 + 1) * aa (n - k.1)
termination_by n => n
decreasing_by omega

lemma aa_zero : aa 0 = 1 := by rw [aa]

lemma aa_succ (n : ℕ) : aa (n + 1) = -∑ k : Fin (n + 1),
    (Nat.choose (2 * (n + 1)) (2 * (k.1 + 1)) : ℤ) * denomCoeff (k.1 + 1) * aa (n - k.1) := by
  rw [aa]

lemma aa_rec (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * n) (2 * k) : ℤ) * denomCoeff k * aa (n - k) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.sub_zero, aa_succ]
  rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose (2 * (m + 1)) (2 * (k + 1)) : ℤ) *
    denomCoeff (k + 1) * aa (m - k))]
  have : ∀ k ∈ Finset.range (m + 1), (Nat.choose (2 * (m + 1)) (2 * (k + 1)) : ℤ) * denomCoeff (k + 1) *
      aa (m + 1 - (k + 1)) = (Nat.choose (2 * (m + 1)) (2 * (k + 1)) : ℤ) * denomCoeff (k + 1) * aa (m - k) :=
    fun k _ => by rw [show m + 1 - (k + 1) = m - k by omega]
  rw [Finset.sum_congr rfl this]
  simp [denomCoeff]

end A227051c2Proof

open A227051c2Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a227051_c2.main := by
  refine ⟨parent_main, fun n => ?_, fun a ha0 harec n => ?_, ⟨aa, fun n => ?_, parent_main aa aa_zero aa_rec⟩⟩
  · rw [← Ea_eq_egf aa aa_zero aa_rec, coeff_Ea_odd]
  · rw [← Ea_eq_egf a ha0 harec, coeff_Ea_even]
    have : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · rw [← Ea_eq_egf aa aa_zero aa_rec, coeff_Ea_even]
    have : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
    field_simp
