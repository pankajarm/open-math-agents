import OMAStatements.S_oeis_a289777_c2
import Mathlib

/-!
The component is read as the modulus of a sum of roots of unity over the prime indices; the lemmas
power_norm and nyquist are adapted, with credit, from @jsnider3 (proofs/oeis-a289777.lean in this
repository), and the existence of a smallest maximizer follows the same author's argument over a
finite interval. Reflection symmetry is new here: at the index n - k each angle changes by a multiple
of 2 pi and a sign, so the cosine sum is unchanged, the sine sum is negated, and the squares agree.
-/

namespace OMAproof289777

open Finset Real OMA.S_oeis_a289777_c2

private def idx (n : ℕ) : Finset ℕ := (range n).filter fun j => (j + 1).Prime

private lemma power_norm (n k : ℕ) (t : ℝ) (ht : t = 2 * π * k / n) :
    power n k = ‖∑ j ∈ idx n, Complex.exp (((j : ℝ) * t : ℝ) * Complex.I)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  have angle (j : ℕ) : (j : ℝ) * t = 2 * π * j * k / n := by rw [ht]; ring
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, angle,
    idx, Finset.sum_filter, power, pow_two]

private lemma reflect (n k : ℕ) (hk : k ≤ n) : power n k = power n (n - k) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [power]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have angle (j : ℕ) : 2 * π * (j : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)
      = (j : ℤ) * (2 * π) - 2 * π * (j : ℝ) * (k : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hk]
    push_cast
    field_simp
  have hcos : (∑ j ∈ Finset.range n, if (j + 1).Prime then
        Real.cos (2 * π * (j : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) else 0)
      = ∑ j ∈ Finset.range n, if (j + 1).Prime then
        Real.cos (2 * π * (j : ℝ) * (k : ℝ) / (n : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hp : (j + 1).Prime
    · simp only [hp, if_true, angle j, Real.cos_int_mul_two_pi_sub]
    · simp [hp]
  have hsin : (∑ j ∈ Finset.range n, if (j + 1).Prime then
        Real.sin (2 * π * (j : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) else 0)
      = -∑ j ∈ Finset.range n, if (j + 1).Prime then
        Real.sin (2 * π * (j : ℝ) * (k : ℝ) / (n : ℝ)) else 0 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hp : (j + 1).Prime
    · simp only [hp, if_true, angle j, Real.sin_int_mul_two_pi_sub]
    · simp [hp]
  unfold power
  rw [hcos, hsin]
  ring

private lemma power_le (n k : ℕ) : power n k ≤ ((primeCount n : ℝ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [power, primeCount]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [power_norm n k (2 * π * k / n) rfl]
  have hb : ‖∑ j ∈ idx n, Complex.exp (((j : ℝ) * (2 * π * k / n) : ℝ) * Complex.I)‖
      ≤ (primeCount n : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ idx n, ‖Complex.exp (((j : ℝ) * (2 * π * k / n) : ℝ) * Complex.I)‖ = 1 :=
      fun j _ => Complex.norm_exp_ofReal_mul_I _
    rw [Finset.sum_congr rfl this]
    simp [primeCount, idx]
  have h0 : (0 : ℝ) ≤ ‖∑ j ∈ idx n, Complex.exp (((j : ℝ) * (2 * π * k / n) : ℝ) * Complex.I)‖ :=
    norm_nonneg _
  nlinarith

private lemma nyquist {m : ℕ} (hm : 1 ≤ m) :
    power (2 * m) m = ((primeCount (2 * m) : ℝ) - 2) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [power_norm (2 * m) m π (by push_cast; field_simp)]
  set P := idx (2 * m) with hP
  have h1 : 1 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩
  have val (j : ℕ) (hj : j ∈ P.erase 1) :
      Complex.exp (((j : ℝ) * π : ℝ) * Complex.I) = 1 := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hj
    have hprime := (mem_filter.mp hmem).2
    have hpar := hprime.eq_two_or_odd
    have he : Even j := ⟨j / 2, by omega⟩
    apply Complex.ext <;>
      simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_nat_mul_pi,
        Real.sin_nat_mul_pi, he.neg_one_pow, Complex.one_re, Complex.one_im]
  have hcard : (P.card : ℝ) = (primeCount (2 * m) : ℝ) := by
    simp [hP, primeCount, idx]
  rw [← sum_erase_add _ _ h1, sum_congr rfl val]
  have hp := card_pos.mpr (show P.Nonempty from ⟨1, h1⟩)
  have eqc : (↑((P.erase 1).card) : ℂ) = (P.card : ℂ) - 1 := by
    rw [card_erase_of_mem h1, Nat.cast_sub (by omega)]; simp
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_one, one_mul,
    Complex.exp_pi_mul_I, eqc]
  rw [show (P.card : ℂ) - 1 + -1 = (((P.card : ℝ) - 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, hcard]

private lemma half_witness (n p : ℕ) (h2 : 2 ≤ p) (hp : p ≤ n - 1) :
    ∃ q : ℕ, 2 ≤ q ∧ 2 * q ≤ n + 2 ∧ power n (q - 1) = power n (p - 1) := by
  by_cases h : 2 * p ≤ n + 2
  · exact ⟨p, h2, h, rfl⟩
  · have h : n + 2 < 2 * p := by omega
    refine ⟨n + 2 - p, by omega, by omega, ?_⟩
    have hpn : p - 1 ≤ n := by omega
    have hq : n + 2 - p - 1 = n - (p - 1) := by omega
    rw [hq, ← reflect n (p - 1) hpn]

private lemma a_spec (n : ℕ) (hn : 4 ≤ n) :
    2 ≤ a n ∧ 2 * a n ≤ n ∧
      ∀ q : ℕ, 2 ≤ q → 2 * q ≤ n → power n (q - 1) ≤ power n (a n - 1) := by
  have hne : {p : ℕ | 2 ≤ p ∧ 2 * p ≤ n ∧
      ∀ q : ℕ, 2 ≤ q → 2 * q ≤ n → power n (q - 1) ≤ power n (p - 1)}.Nonempty := by
    obtain ⟨p, hp, hmax⟩ := (Icc 2 (n / 2)).exists_max_image (fun q => power n (q - 1))
      ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨hp1, hp2⟩ := mem_Icc.mp hp
    exact ⟨p, hp1, by omega, fun q hq hq' => hmax q (mem_Icc.mpr ⟨hq, by omega⟩)⟩
  exact Nat.sInf_mem hne

end OMAproof289777

open OMAproof289777 OMA.S_oeis_a289777_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289777_c2.main :=
  ⟨reflect, fun _ hm => nyquist hm, power_le, half_witness, a_spec⟩
