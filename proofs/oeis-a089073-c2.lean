import OMAStatements.S_oeis_a089073_c2

-- Edition of oeis-a089073. The lemmas dnum, rEq, odeEq, tRec, gRel and parent_main are the merged
-- parent proof proofs/oeis-a089073.lean, credited in its header to @ivillar, split into named
-- steps so that the coefficient recurrence can be reused; the closing lemmas add the relation
-- a(2k+1) = 2*a(2k) of the entry's formula field.

open PowerSeries

namespace OMA.P89073c2

private theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

/-- The cubic gives a first-order equation for T. -/
lemma rEq (T : ℚ⟦X⟧) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) :
    (1 - 108*X^4) * derivative ℚ T = 12*X + 72*X^3*T - 8*X*T^2 := by
  have hd := congrArg (derivative ℚ) hT
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 4] at hd
  have two : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hh := congrArg constantCoeff h
    norm_num [map_ofNat] at hh
  apply mul_left_cancel₀ two
  linear_combination
    (6*X^2 + (1-72*X^4)*T - 4*X^2*T^2) * hd +
    (24*X + (-2+216*X^4)*derivative ℚ T + 144*X^3*T +
      12*X^2*T*derivative ℚ T + 8*X*T^2) * hT

/-- Differentiating once more gives a second-order equation with shifts separated by four. -/
lemma odeEq (T : ℚ⟦X⟧) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) :
    (X - 108*X^5) * derivative ℚ (derivative ℚ T) +
      (3 - 540*X^4) * derivative ℚ T - 240*X^3*T = 16*X := by
  have r := rEq T hT
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum 108, dnum 12, dnum 72, dnum 8] at dr
  have nz : (1 - 108*X^4 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    simpa using congrArg constantCoeff h
  apply mul_left_cancel₀ nz
  linear_combination X*(1-108*X^4) * dr + (3-36*X^4-16*X^2*T) * r - 32*X * hT

/-- The coefficients of T satisfy a recurrence with step four. -/
lemma tRec (T : ℚ⟦X⟧) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (k : ℕ) :
    ((k : ℚ)+4)*(k+6)*coeff (k+4) T = (108*k*(k+4)+240)*coeff k T := by
  have ode := odeEq T hT
  have e := congrArg (coeff (k+3)) ode
  clear * - e
  rcases k with _|_|k <;>
    simp (disch := omega) [sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_derivative] at e <;>
    simp only [Nat.cast_zero, Nat.cast_succ, coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e

/-- The coefficients of G in terms of those of T. -/
lemma gRel (T G : ℚ⟦X⟧) (hG : 2 * G = (1 + 2 * X) * T - 1) (k : ℕ) :
    coeff (k+1) G = (coeff (k+1) T + 2 * coeff k T)/2 := by
  have e := congrArg (coeff (k+1)) hG
  simp [add_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _)] at e
  linear_combination e / 2

set_option maxHeartbeats 1800000 in
/-- Mathar's recurrence, the parent main, proved here and not assumed. -/
lemma parent_main (T G : ℚ⟦X⟧) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1)
    (hG : 2 * G = (1 + 2 * X) * T - 1) : ∀ n : ℕ, 5 ≤ n →
    (398 * (n : ℚ) - 125 * (n : ℚ) ^ 2 - 116 * (n : ℚ) ^ 3 + 23 * (n : ℚ) ^ 4) * coeff n G + (-120 - 564 * (n : ℚ) + 324 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (240 + 1128 * (n : ℚ) - 648 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-480 - 2256 * (n : ℚ) + 1296 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (-46800 + 129360 * (n : ℚ) - 99588 * (n : ℚ) ^ 2 + 27432 * (n : ℚ) ^ 3 - 2484 * (n : ℚ) ^ 4) * coeff (n - 4) G = 0 := by
  intro n hn
  have t := tRec T hT
  have g := gRel T G hG
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat]
  rw [g (m+4), g (m+3), g (m+2), g (m+1), g m]
  have t1 := t (m+1)
  push_cast at t1
  linear_combination ((23*((m : ℚ)+5)^2 - 162*(m+5) + 199) / 2) * t1 +
    (23*((m : ℚ)+5)^2 - 116*(m+5) + 60) * t m

/-- The first odd coefficient of T vanishes. -/
lemma coeff_one (T : ℚ⟦X⟧) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (h0 : coeff 0 T = 1) :
    coeff 1 T = 0 := by
  have e1 := congrArg (coeff 1) hT
  simp [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, h0] at e1
  linarith [e1]

/-- The second odd coefficient of T vanishes. -/
lemma coeff_three (T : ℚ⟦X⟧) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (h0 : coeff 0 T = 1) :
    coeff 3 T = 0 := by
  have h1 := coeff_one T hT h0
  have e3 := congrArg (coeff 3) hT
  simp [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, h0, h1, ← map_ofNat (C : ℚ →+* _), coeff_C, coeff_X] at e3
  linarith [e3]

/-- Every odd coefficient of T vanishes, so T is the series B of the entry in the square of the
variable. -/
lemma oddT (T : ℚ⟦X⟧) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (h0 : coeff 0 T = 1) :
    ∀ j : ℕ, coeff (2 * j + 1) T = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simpa using coeff_one T hT h0
    | 1 => simpa using coeff_three T hT h0
    | (i + 2) =>
      have hi := ih i (by omega)
      have ht := tRec T hT (2 * i + 1)
      rw [hi, mul_zero] at ht
      have hprod : (((2 * i + 1 : ℕ) : ℚ) + 4) * (((2 * i + 1 : ℕ) : ℚ) + 6) ≠ 0 := by
        positivity
      have hz : coeff (2 * i + 1 + 4) T = 0 := by
        rcases mul_eq_zero.1 ht with h | h
        · exact absurd h hprod
        · exact h
      rw [show 2 * (i + 2) + 1 = 2 * i + 1 + 4 by ring]
      exact hz

/-- Deutsch's relation between the odd and the even terms of the sequence. -/
lemma deutsch (T G : ℚ⟦X⟧) (hT : T ^ 2 - 4 * X ^ 2 * T ^ 3 = 1) (h0 : coeff 0 T = 1)
    (hG : 2 * G = (1 + 2 * X) * T - 1) :
    ∀ j : ℕ, 1 ≤ j → coeff (2 * j + 1) G = 2 * coeff (2 * j) G := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hodd := oddT T hT h0
  have hup : coeff (2 * (i + 1) + 1) G = coeff (2 * (i + 1)) T := by
    have := gRel T G hG (2 * (i + 1))
    rw [hodd (i + 1)] at this
    rw [this]
    ring
  have hdown : coeff (2 * (i + 1)) G = coeff (2 * (i + 1)) T / 2 := by
    have := gRel T G hG (2 * i + 1)
    rw [hodd i] at this
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring] at this
    rw [this]
    ring
  rw [hup, hdown]
  ring

end OMA.P89073c2

open OMA.P89073c2 OMA.S_oeis_a089073_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a089073_c2.main := by
  intro T G hT h0 hG
  exact ⟨parent_main T G hT hG, oddT T hT h0, deutsch T G hT h0 hG⟩
