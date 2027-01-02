import OMAStatements.S_oeis_a094856_c2
import Mathlib

/-! Proof of oeis-a094856-c2. Part (i) is the proof on upstream main of the former edition
(proofs/oeis-a094856.lean; solution PR #13498 by @treybeathard-jpg, shorter-proof PR #46905 by
@kristianstoyl), copied unchanged in the namespace `A094856C2.Former` with its theorem renamed
`part1`. The new part uses none of its lemmas except `rec_step` through `part1`: the series B
with coefficients q(n)/n! satisfies (1-4x) B' = B, hence B^4 (1-4x) = 1 by `derivative.ext`;
any D with `Root4 D` has (B D)^4 = 1 and constant term 1, so B D = 1; the Cauchy product of
exp(4x) and B is the former edition's sum. -/

namespace A094856C2.Former

open OMA.S_oeis_a094856_c2 Finset

-- Separate the shifted product in Pascal's rule, then absorb its extra factor.
private def S (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℤ) * (4 ^ ij.2 * f ij.1)

private lemma pascal (f n) : S f (n + 1) = 4 * S f n + S (fun i => f (i + 1)) n := by
  unfold S
  rw [sum_antidiagonal_choose_succ_mul (fun i j => (4 : ℤ) ^ j * f i), mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun ij h => by
      rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 h).symm]

private lemma rec_step (m : ℕ) :
    a (m + 1 + 1) = (4 * m + 9) * a (m + 1) - 16 * (m + 1) * a m := by
  have h : S (fun i => q (i + 1)) (m + 1) - S q (m + 1) =
      4 * (m + 1) * S (fun i => q (i + 1)) m := by
    unfold S
    rw [← sum_sub_distrib, Nat.sum_antidiagonal_succ, mul_sum]
    simp [q, prod_range_succ, -sum_sub_distrib]
    refine sum_congr rfl fun ij _ => ?_
    have := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq m ij.1)
    push_cast at this
    grind
  show S q _ = _ * S q _ - _ * S q _
  linear_combination pascal q (m + 1) + h - 4 * (m + 1) * pascal q m

theorem part1 :
    (∀ n : ℕ, 2 ≤ n → a n-(4*(n:ℤ)+1)*a (n-1)+16*((n:ℤ)-1)*a (n-2)=0) ∧
    (∀ k : ℕ, 0<k → ∃ N p : ℕ, 0<p ∧ ∀ n, N ≤ n →
      Int.ModEq (k:ℤ) (a (n+p)) (a n)) := by
  constructor
  · rintro (_ | _ | m) h <;> try omega
    simp [rec_step]
    ring
  · intro k hk
    have : NeZero k := ⟨hk.ne'⟩
    -- A repeated triple gives a period for every later index.
    let f (n : ℕ) := ((n, a n, a (n + 1)) : ZMod k × ZMod k × ZMod k)
    obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite f
    wlog lt : x < y generalizing x y
    · exact this y x hxy.symm h.symm (by omega)
    refine ⟨x, y - x, by omega, fun n hn => ?_⟩
    suffices f (n + (y - x)) = f n from
      (ZMod.intCast_eq_intCast_iff ..).mp (congrArg (·.2.1) this)
    induction n, hn using Nat.le_induction with
    | base => rwa [Nat.add_sub_of_le lt.le, eq_comm]
    | succ n _ ih =>
      rw [Nat.succ_add]
      simp [f, rec_step] at ih ⊢
      grind

end A094856C2.Former

namespace A094856C2

open OMA.S_oeis_a094856_c2 Finset PowerSeries

/-- The binomial series (1-4x)^(-1/4), with coefficients q(n)/n!. -/
private noncomputable def B : ℚ⟦X⟧ := mk fun n => (q n : ℚ) / (n.factorial : ℚ)

private lemma q_succ (n : ℕ) : (q (n + 1) : ℚ) = (4 * n + 1) * q n := by
  simp [q, prod_range_succ]; ring

private lemma coeff_dB (n : ℕ) :
    coeff n (derivative ℚ B) = (4 * n + 1) * ((q n : ℚ) / (n.factorial : ℚ)) := by
  rw [coeff_derivative, B, coeff_mk, q_succ, Nat.factorial_succ]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma dB : derivative ℚ B * (1 - 4 * X) = B := by
  ext n
  rw [mul_sub, mul_one, map_sub, show derivative ℚ B * (4 * X) = X * (4 * derivative ℚ B) by ring]
  rcases n with _ | n
  · rw [coeff_dB, coeff_zero_X_mul]; simp [B, q]
  · rw [coeff_succ_X_mul, coeff_dB, show coeff n (4 * derivative ℚ B) = 4 * coeff n (derivative ℚ B) by
      rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) by rfl]; exact coeff_C_mul _ _ _]
    rw [coeff_dB, B, coeff_mk, q_succ, Nat.factorial_succ]
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma B4 : B ^ 4 * (1 - 4 * X) = 1 := by
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_pow]
    simp only [map_sub, derivative_one, smul_eq_mul]
    have h4 : derivative ℚ (4 * X : ℚ⟦X⟧) = 4 := by
      rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) by rfl, Derivation.leibniz]; simp
    rw [h4]
    have := dB
    norm_num
    linear_combination (4 * B ^ 3) * this
  · simp [B, q]


private lemma Dinv (D : ℚ⟦X⟧) (h : Root4 D) : D⁻¹ = B := by
  rw [inv_eq_iff_mul_eq_one (by rw [h.2]; norm_num)]
  have hu4 : (B * D) ^ 4 = 1 := by rw [mul_pow, h.1, B4]
  have hc : constantCoeff (B * D) = 1 := by
    rw [map_mul, h.2, ← coeff_zero_eq_constantCoeff_apply, B, coeff_mk]; simp [q]
  have h0 : (B * D - 1) * ((B * D) ^ 3 + (B * D) ^ 2 + B * D + 1) = 0 := by
    linear_combination hu4
  rcases mul_eq_zero.1 h0 with h1 | h2
  · linear_combination h1
  · exfalso
    have := congrArg constantCoeff h2
    simp only [map_add, map_pow, hc, map_one, map_zero] at this
    norm_num at this

private lemma cB : constantCoeff B = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, B, coeff_mk]; simp [q]

private lemma root_Binv : Root4 B⁻¹ := by
  refine ⟨?_, by rw [constantCoeff_inv, cB, inv_one]⟩
  have h1 : B⁻¹ * B = 1 := by rw [mul_comm]; exact PowerSeries.mul_inv_cancel B (by rw [cB]; norm_num)
  calc B⁻¹ ^ 4 = B⁻¹ ^ 4 * (B ^ 4 * (1 - 4 * X)) := by rw [B4, mul_one]
    _ = (B⁻¹ * B) ^ 4 * (1 - 4 * X) := by ring
    _ = 1 - 4 * X := by rw [h1, one_pow, one_mul]

private lemma egf_eq (D : ℚ⟦X⟧) (h : Root4 D) : egf D = B * rescale (4 : ℚ) (exp ℚ) := by
  rw [egf, Dinv D h, mul_comm]

private lemma e_eq (D : ℚ⟦X⟧) (h : Root4 D) (n : ℕ) : e D n = (a n : ℚ) := by
  rw [e, egf_eq D h, coeff_mul, a, mul_sum]
  push_cast
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  have hij : i + j = n := mem_antidiagonal.1 hp
  subst hij
  rw [B, coeff_mk, coeff_rescale, coeff_exp, weight]
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at hc
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  rw [← hc]
  simp only [eq_ratCast, Rat.cast_id]
  push_cast
  field_simp

private lemma dE : derivative ℚ (rescale (4 : ℚ) (exp ℚ)) = 4 * rescale (4 : ℚ) (exp ℚ) := by
  ext n
  rw [coeff_derivative, show (4 : ℚ⟦X⟧) = C (4 : ℚ) by rfl, coeff_C_mul, coeff_rescale,
    coeff_rescale, coeff_exp, coeff_exp, Nat.factorial_succ]
  simp only [eq_ratCast, Rat.cast_id]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private def r : ℕ → ZMod 7 × ZMod 7
  | 0 => (1, 5)
  | m + 1 => ((r m).2, (4 * ((m : ZMod 7) + 2) + 1) * (r m).2 - 16 * ((m : ZMod 7) + 1) * (r m).1)

private lemma r_succ (m : ℕ) : r (m + 1) =
    ((r m).2, (4 * ((m : ZMod 7) + 2) + 1) * (r m).2 - 16 * ((m : ZMod 7) + 1) * (r m).1) := rfl

private lemma r_eq (m : ℕ) : r m = ((a m : ZMod 7), (a (m + 1) : ZMod 7)) := by
  induction m with
  | zero =>
    have h0 : a 0 = 1 := by decide
    have h1 : a 1 = 5 := by decide
    simp [r, h0, h1]
  | succ m ih =>
    rw [r, ih]
    have := congrArg (Int.cast (R := ZMod 7)) (Former.part1.1 (m + 2) (by omega))
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at this
    push_cast at this
    ext
    · rfl
    · show _ = ((a (m + 2) : ℤ) : ZMod 7)
      simp only
      linear_combination (-1 : ZMod 7) * this

private lemma r_per (n : ℕ) : r (n + 21) = r n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 21 = (n + 21) + 1 by ring, r_succ, ih, r_succ]
    push_cast
    rw [show (21 : ZMod 7) = 0 from rfl, add_zero]

private lemma r_min : ∀ p < 21, 0 < p → ∃ n < 21, (r (n + p)).1 ≠ (r n).1 := by decide

private lemma dvd7 (x y : ℤ) : (∃ z : ℤ, (x : ℚ) - y = 7 * z) ↔ (x : ZMod 7) = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨-z, by have : ((y - x : ℤ) : ℚ) = ((7 * -z : ℤ) : ℚ) := by push_cast; linarith
                  exact_mod_cast this⟩
  · rintro ⟨z, hz⟩
    have : ((x - y : ℤ) : ℚ) = ((7 * -z : ℤ) : ℚ) := by rw [show x - y = -(y - x) by ring, hz]; push_cast; ring
    exact ⟨-z, by push_cast at this ⊢; linarith⟩

end A094856C2

open A094856C2 OMA.S_oeis_a094856_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a094856_c2.main := by
  refine ⟨Former.part1, ⟨B⁻¹, root_Binv, fun D hD => by
    rw [eq_inv_iff_mul_eq_one (by rw [cB]; norm_num), ← Dinv D hD]
    exact PowerSeries.mul_inv_cancel D (by rw [hD.2]; norm_num)⟩,
    e_eq, ?_, ?_, ?_, ?_⟩
  · intro D hD
    rw [egf_eq D hD, Derivation.leibniz, dE, smul_eq_mul, smul_eq_mul]
    have := dB
    linear_combination (-(rescale (4 : ℚ) (exp ℚ))) * this
  · intro D hD n hn
    rw [e_eq D hD, e_eq D hD, e_eq D hD]
    have := congrArg (Int.cast (R := ℚ)) (Former.part1.1 n hn)
    push_cast at this
    linarith
  · intro D hD k hk
    obtain ⟨N, p, hp, h⟩ := Former.part1.2 k hk
    refine ⟨N, p, hp, fun n hn => ?_⟩
    obtain ⟨z, hz⟩ := (h n hn).symm.dvd
    refine ⟨z, ?_⟩
    rw [e_eq D hD, e_eq D hD]
    have : ((a (n + p) - a n : ℤ) : ℚ) = ((k * z : ℤ) : ℚ) := by rw [hz]
    push_cast at this
    exact this
  · intro D hD
    refine ⟨fun n => ?_, fun p hp hp21 => ?_⟩
    · rw [e_eq D hD, e_eq D hD, dvd7]
      have := congrArg Prod.fst (r_per n)
      rwa [r_eq, r_eq] at this
    · obtain ⟨n, -, hn⟩ := r_min p hp21 hp
      refine ⟨n, ?_⟩
      rw [e_eq D hD, e_eq D hD, dvd7]
      rwa [r_eq, r_eq] at hn
