import OMAStatements.S_oeis_a010905_c2

/-!
# Proof of `oeis-a010905-c2`

- Part 1 (`rec_proof`): Barker's recurrence `a n = 4 * a (n - 1) - a (n - 2)` for `n ≥ 2` via
  the quadratic invariant `a(n + 1)^2 - 4 * a(n) * a(n + 1) + a(n)^2 = 1`, preserved from
  `proofs/oeis-a010905.lean` (`@ivillar`, PR 13077; shortened by `@umarsxlim`, PR 46539, and
  `@kaijin7`, PR 397964).
- Part 2 (`gf_mul`, `gf_eq`): Coefficientwise verification of `(1 - 4X + X^2) * gf = 4 - X` in
  `PowerSeries ℚ`, followed by multiplying by the unit inverse `(1 - 4X + X^2)⁻¹`.
- Part 3 (`binet`): Using `(1 ± √3)^2 = 2 * (2 ± √3)` and that `2 ± √3` are roots of
  `t^2 - 4t + 1 = 0`, two-step induction yields `(a n : ℝ) * (2 * √3) = (2 + √3)^(n + 2) - (2 - √3)^(n + 2)`,
  which simplifies directly to the exact Binet formula.

Credit: `@pankajarm`; extending `oeis-a010905` by `@ivillar` (statement, PR 9335; first proof,
PR 13077), `@umarsxlim` (proof shortening, PR 46539), and `@kaijin7` (proof shortening,
PR 397964).
-/

namespace A010905C2

open PowerSeries OMA.S_oeis_a010905_c2

private lemma rec_proof : ∀ n : ℕ, 2 ≤ n → a n = 4 * a (n - 1) - a (n - 2) := by
  have step (x y : ℤ) (hx : 4 ≤ x) (h : y ^ 2 - 4 * x * y + x ^ 2 = 1) :
      ⌊(y : ℚ) ^ 2 / x + 1 / 2⌋ = 4 * y - x := by
    qify at hx h
    rw [Int.floor_eq_iff, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity),
      div_lt_iff₀ (by positivity)]
    push_cast
    constructor <;> linarith
  have key (n : ℕ) : 4 ≤ a n ∧ a n ≤ a (n + 1) ∧ a (n + 1) ^ 2 - 4 * a n * a (n + 1) + a n ^ 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have e : a (n + 1 + 1) = 4 * a (n + 1) - a n := step _ _ ih.1 ih.2.2
      rw [e]
      exact ⟨by linarith, by linarith, by linear_combination ih.2.2⟩
  rintro (_ | _ | n) h <;> try omega
  exact step _ _ (key n).1 (key n).2.2

private lemma a_step (n : ℕ) : a (n + 2) = 4 * a (n + 1) - a n := by
  simpa using rec_proof (n + 2) (by omega)

private lemma gf_mul : (1 - 4 * (X : PowerSeries ℚ) + X ^ 2) * gf = 4 - X := by
  have h4 : (4 : PowerSeries ℚ) = C 4 := (map_ofNat (C (R := ℚ)) 4).symm
  have h1 : (1 - 4 * (X : PowerSeries ℚ) + X ^ 2) * gf =
      gf - C 4 * (X * gf) + X * (X * gf) := by
    rw [← h4]
    ring
  have h2 : (4 : PowerSeries ℚ) - X = C 4 - X := by rw [h4]
  ext n
  rw [h1, h2]
  cases n with
  | zero =>
    simp [gf, a]
  | succ m =>
    cases m with
    | zero =>
      simp [gf, a]
      norm_num
    | succ k =>
      have hk : (a (k + 2) : ℚ) = 4 * (a (k + 1) : ℚ) - (a k : ℚ) := by
        exact_mod_cast a_step k
      simp [gf, coeff_X]
      linarith

private lemma gf_eq :
    gf = (4 - (X : PowerSeries ℚ)) * (1 - 4 * X + X ^ 2)⁻¹ := by
  have hinv : (1 - 4 * (X : PowerSeries ℚ) + X ^ 2) * (1 - 4 * X + X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  calc
    gf = (1 - 4 * (X : PowerSeries ℚ) + X ^ 2) * gf * (1 - 4 * X + X ^ 2)⁻¹ := by
      rw [mul_right_comm, hinv, one_mul]
    _ = (4 - X) * (1 - 4 * X + X ^ 2)⁻¹ := by
      rw [gf_mul]

private lemma binet_aux : ∀ n : ℕ,
    (a n : ℝ) * (2 * Real.sqrt 3) =
      (2 + Real.sqrt 3) ^ (n + 2) - (2 - Real.sqrt 3) ^ (n + 2) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα : (2 + Real.sqrt 3) ^ 2 = 4 * (2 + Real.sqrt 3) - 1 := by nlinarith
  have hβ : (2 - Real.sqrt 3) ^ 2 = 4 * (2 - Real.sqrt 3) - 1 := by nlinarith
  have hboth : ∀ n : ℕ,
      (a n : ℝ) * (2 * Real.sqrt 3) =
        (2 + Real.sqrt 3) ^ (n + 2) - (2 - Real.sqrt 3) ^ (n + 2) ∧
      (a (n + 1) : ℝ) * (2 * Real.sqrt 3) =
        (2 + Real.sqrt 3) ^ (n + 3) - (2 - Real.sqrt 3) ^ (n + 3) := by
    intro n
    induction n with
    | zero =>
      constructor
      · simp only [a, Int.cast_ofNat, Nat.zero_add]
        ring
      · simp only [a, Int.cast_ofNat, Nat.zero_add]
        nlinarith
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (a (k + 2) : ℝ) = 4 * (a (k + 1) : ℝ) - (a k : ℝ) := by
        exact_mod_cast a_step k
      calc
        (a (k + 2) : ℝ) * (2 * Real.sqrt 3)
            = 4 * ((a (k + 1) : ℝ) * (2 * Real.sqrt 3)) - (a k : ℝ) * (2 * Real.sqrt 3) := by
              rw [hrec]; ring
        _ = 4 * ((2 + Real.sqrt 3) ^ (k + 3) - (2 - Real.sqrt 3) ^ (k + 3)) -
              ((2 + Real.sqrt 3) ^ (k + 2) - (2 - Real.sqrt 3) ^ (k + 2)) := by
              rw [ih.1, ih.2]
        _ = (2 + Real.sqrt 3) ^ (k + 2) * (4 * (2 + Real.sqrt 3) - 1) -
              (2 - Real.sqrt 3) ^ (k + 2) * (4 * (2 - Real.sqrt 3) - 1) := by
              ring
        _ = (2 + Real.sqrt 3) ^ (k + 2) * (2 + Real.sqrt 3) ^ 2 -
              (2 - Real.sqrt 3) ^ (k + 2) * (2 - Real.sqrt 3) ^ 2 := by
              rw [← hα, ← hβ]
        _ = (2 + Real.sqrt 3) ^ (k + 4) - (2 - Real.sqrt 3) ^ (k + 4) := by
              ring
  exact fun n => (hboth n).1

private lemma binet (n : ℕ) :
    (a n : ℝ) =
      ((1 + Real.sqrt 3) ^ (2 * n + 4) - (1 - Real.sqrt 3) ^ (2 * n + 4)) /
        ((2 : ℝ) ^ (n + 3) * Real.sqrt 3) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (1 + Real.sqrt 3) ^ 2 = 2 * (2 + Real.sqrt 3) := by nlinarith
  have hm : (1 - Real.sqrt 3) ^ 2 = 2 * (2 - Real.sqrt 3) := by nlinarith
  have h1 : (1 + Real.sqrt 3) ^ (2 * n + 4) = (2 : ℝ) ^ (n + 2) * (2 + Real.sqrt 3) ^ (n + 2) := by
    rw [show 2 * n + 4 = 2 * (n + 2) by omega, pow_mul, hp, mul_pow]
  have h2 : (1 - Real.sqrt 3) ^ (2 * n + 4) = (2 : ℝ) ^ (n + 2) * (2 - Real.sqrt 3) ^ (n + 2) := by
    rw [show 2 * n + 4 = 2 * (n + 2) by omega, pow_mul, hm, mul_pow]
  have hden : (2 : ℝ) ^ (n + 3) * Real.sqrt 3 ≠ 0 := by positivity
  rw [eq_div_iff hden, h1, h2]
  have hpow : (2 : ℝ) ^ (n + 3) = (2 : ℝ) ^ (n + 2) * 2 := by ring
  calc
    (a n : ℝ) * ((2 : ℝ) ^ (n + 3) * Real.sqrt 3)
        = (2 : ℝ) ^ (n + 2) * ((a n : ℝ) * (2 * Real.sqrt 3)) := by rw [hpow]; ring
    _ = (2 : ℝ) ^ (n + 2) * ((2 + Real.sqrt 3) ^ (n + 2) - (2 - Real.sqrt 3) ^ (n + 2)) := by
          rw [binet_aux n]
    _ = (2 : ℝ) ^ (n + 2) * (2 + Real.sqrt 3) ^ (n + 2) -
          (2 : ℝ) ^ (n + 2) * (2 - Real.sqrt 3) ^ (n + 2) := by ring

end A010905C2

theorem OMA.solution : type_of% @OMA.S_oeis_a010905_c2.main :=
  ⟨A010905C2.rec_proof, ⟨A010905C2.gf_mul, A010905C2.gf_eq⟩, A010905C2.binet⟩
