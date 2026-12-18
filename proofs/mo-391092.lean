import OMAStatements.S_mo_391092
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic

namespace OMA.S_mo_391092.Proof

private lemma part1 (p m : ℕ) (χ : ℤ → ℤ)
    (hmul : ∀ x y : ℤ, χ (x * y) = χ x * χ y)
    (hneg : χ (-1) = -1)
    (hm : χ (m : ℤ) = 1 ∨ χ (m : ℤ) = -1) :
    χ (-((p * m * m : ℕ) : ℤ)) = -χ (p : ℤ) := by
  have hcast : -((p * m * m : ℕ) : ℤ) = (-1 : ℤ) * ((p : ℤ) * ((m : ℤ) * (m : ℤ))) := by
    push_cast; ring
  rw [hcast, hmul, hmul, hmul, hneg]
  rcases hm with h | h <;> rw [h] <;> ring

private lemma part2 (p h D : ℕ) (a b : ℤ)
    (hp : Nat.Prime p) (hh : 1 ≤ h) (hD : 1 ≤ D)
    (heq : a * a + (D : ℤ) * (b * b) = 4 * ((p ^ h : ℕ) : ℤ))
    (hndvd : ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    b ≠ 0 ∧ D ≤ 4 * p ^ h ∧
      (4 < D → Real.log ((D : ℝ) / 4) / Real.log (p : ℝ) ≤ (h : ℝ)) := by
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero, mul_zero, add_zero] at heq
    have hpdvd_pow : (p : ℤ) ∣ ((p ^ h : ℕ) : ℤ) := by
      have : p ∣ p ^ h := dvd_pow_self p (by omega)
      exact_mod_cast this
    have hpdvd_aa : (p : ℤ) ∣ a * a := by
      rw [heq]
      exact dvd_mul_of_dvd_right hpdvd_pow 4
    have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpdvd_a : (p : ℤ) ∣ a := (hp_prime.dvd_or_dvd hpdvd_aa).elim id id
    exact hndvd ⟨hpdvd_a, by rw [hb0]; exact dvd_zero _⟩
  have hDle : D ≤ 4 * p ^ h := by
    have hb2 : (1 : ℤ) ≤ b * b := by
      have : 0 < b * b := mul_self_pos.mpr hb
      omega
    have ha2 : (0 : ℤ) ≤ a * a := mul_self_nonneg a
    have hDZ : (D : ℤ) ≤ 4 * ((p ^ h : ℕ) : ℤ) := by nlinarith
    exact_mod_cast hDZ
  refine ⟨hb, hDle, fun h4 => ?_⟩
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hD4_pos : 0 < (D : ℝ) / 4 := by
    have : (4 : ℝ) < (D : ℝ) := by exact_mod_cast h4
    linarith
  have hD4_le : (D : ℝ) / 4 ≤ (p : ℝ) ^ h := by
    have hDleR : (D : ℝ) ≤ 4 * (p : ℝ) ^ h := by exact_mod_cast hDle
    linarith
  have hlog_le : Real.log ((D : ℝ) / 4) ≤ Real.log ((p : ℝ) ^ h) :=
    Real.log_le_log hD4_pos hD4_le
  rw [Real.log_pow] at hlog_le
  exact (div_le_iff₀ hlogp_pos).mpr hlog_le

private lemma part3 (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ D₁ : ℝ, Real.exp 1 < D₁ ∧ ∀ D : ℝ, D₁ ≤ D → goldfeldBound c 3 2 D < ε := by
  let K : ℝ := max 1 (Real.log (c / ε) + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : Real.log (c / ε) + 1 ≤ K := le_max_right _ _
  let D₁ : ℝ := Real.exp (Real.exp (K ^ 2))
  have hD₁_gt : Real.exp 1 < D₁ := by
    apply Real.exp_lt_exp.mpr
    have hKsq : (0 : ℝ) < K ^ 2 := by positivity
    exact Real.one_lt_exp_iff.mpr hKsq
  refine ⟨D₁, hD₁_gt, fun D hD => ?_⟩
  have hD_pos : 0 < D := lt_trans (Real.exp_pos 1) (lt_of_lt_of_le hD₁_gt hD)
  have hlogD_ge : Real.exp (K ^ 2) ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos _) hD
    simpa [D₁, Real.log_exp] using h
  have hlogD_pos : 0 < Real.log D := lt_of_lt_of_le (Real.exp_pos _) hlogD_ge
  have hloglogD_ge : K ^ 2 ≤ Real.log (Real.log D) := by
    have h := Real.log_le_log (Real.exp_pos _) hlogD_ge
    simpa [Real.log_exp] using h
  have hsqrt_ge : K ≤ Real.sqrt (3 * Real.log (Real.log D)) := by
    rw [← Real.sqrt_sq (le_trans (by norm_num) hK1)]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hexp_arg : -21 * Real.sqrt (3 * Real.log (Real.log D)) < -Real.log (c / ε) := by
    linarith
  have hexp_lt : Real.exp (-21 * Real.sqrt (3 * Real.log (Real.log D))) < Real.exp (-Real.log (c / ε)) :=
    Real.exp_lt_exp.mpr hexp_arg
  rw [Real.exp_neg, Real.exp_log (div_pos hc hε), inv_div] at hexp_lt
  simp only [goldfeldBound, Nat.cast_ofNat]
  have h0 : (3 - 2 - 1 : ℕ) = 0 := rfl
  rw [h0, pow_zero, mul_one]
  have hmul := mul_lt_mul_of_pos_left hexp_lt hc
  have hcancel : c * (ε / c) = ε := mul_div_cancel₀ ε (ne_of_gt hc)
  linarith

private lemma part4 (c M : ℝ) (hc : 0 < c) :
    ∃ D₂ : ℝ, Real.exp 1 < D₂ ∧ ∀ D : ℝ, D₂ ≤ D → M < goldfeldBound c 3 1 D := by
  let u₀ : ℝ := max 6000 (2 * (|M| / c + 1))
  have hu0_6000 : 6000 ≤ u₀ := le_max_left _ _
  have hu0_M : 2 * (|M| / c + 1) ≤ u₀ := le_max_right _ _
  let D₂ : ℝ := Real.exp (Real.exp u₀)
  have hD₂_gt : Real.exp 1 < D₂ := by
    apply Real.exp_lt_exp.mpr
    exact Real.one_lt_exp_iff.mpr (by linarith)
  refine ⟨D₂, hD₂_gt, fun D hD => ?_⟩
  have hlogD_ge : Real.exp u₀ ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos _) hD
    simpa [D₂, Real.log_exp] using h
  have hlogD_pos : 0 < Real.log D := lt_of_lt_of_le (Real.exp_pos _) hlogD_ge
  let u : ℝ := Real.log (Real.log D)
  have hu_ge : u₀ ≤ u := by
    have h := Real.log_le_log (Real.exp_pos _) hlogD_ge
    simpa [Real.log_exp] using h
  have hu_6000 : 6000 ≤ u := le_trans hu0_6000 hu_ge
  have hsqrt_le : 21 * Real.sqrt (3 * u) ≤ u / 2 := by
    have h1 : Real.sqrt (3 * u) ≤ u / 42 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hlogD_eq : Real.log D = Real.exp u := (Real.exp_log hlogD_pos).symm
  simp only [goldfeldBound, Nat.cast_ofNat]
  have h1 : (3 - 1 - 1 : ℕ) = 1 := rfl
  rw [h1, pow_one]
  change M < c * Real.log D * Real.exp (-21 * Real.sqrt (3 * u))
  rw [hlogD_eq, mul_assoc, ← Real.exp_add]
  have harg : |M| / c + 1 ≤ u + -21 * Real.sqrt (3 * u) := by linarith
  have hexp_ge : |M| / c + 1 < Real.exp (u + -21 * Real.sqrt (3 * u)) := by
    have h1 := Real.add_one_le_exp (u + -21 * Real.sqrt (3 * u))
    linarith
  have hmul := mul_lt_mul_of_pos_left hexp_ge hc
  have hM_le : M ≤ |M| := le_abs_self M
  have hcalc : c * (|M| / c + 1) = |M| + c := by
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hc), mul_one]
  linarith

private lemma part5 (p m n : ℕ) (c D_min : ℝ)
    (hp : Nat.Prime p) (hn : 1 ≤ n) (hc : 0 < c) :
    ∃ D_max : ℕ, ∀ (D : ℕ) (χ : ℤ → ℤ),
      1 ≤ D →
      (∀ x y : ℤ, χ (x * y) = χ x * χ y) →
      χ (-1) = -1 →
      (χ (m : ℤ) = 1 ∨ χ (m : ℤ) = -1) →
      (χ (p : ℤ) = 1 ∨ χ (p : ℤ) = -1) →
      (χ (-((p * m * m : ℕ) : ℤ)) = 1 → D_min ≤ (D : ℝ) →
        goldfeldBound c 3 1 (D : ℝ) < (n : ℝ)) →
      (χ (p : ℤ) = 1 →
        ∃ a b : ℤ, a * a + (D : ℤ) * (b * b) = 4 * ((p ^ n : ℕ) : ℤ) ∧
          ¬((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) →
      D ≤ D_max := by
  rcases part4 c (n : ℝ) hc with ⟨D₂, _, hD₂⟩
  refine ⟨max (4 * p ^ n) (max (Nat.ceil D_min) (Nat.ceil D₂)), ?_⟩
  intro D χ hD hmul hneg hm hpχ hμ1 hμ2
  rcases hpχ with hp1 | hpm1
  · rcases hμ2 hp1 with ⟨a, b, heq, hndvd⟩
    have hle := (part2 p n D a b hp hn hD heq hndvd).2.1
    exact le_trans hle (le_max_left _ _)
  · by_contra hgt
    push_neg at hgt
    have h1 : Nat.ceil D_min ≤ D := by
      have : max (Nat.ceil D_min) (Nat.ceil D₂) < D := lt_of_le_of_lt (le_max_right _ _) hgt
      exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) this)
    have h2 : Nat.ceil D₂ ≤ D := by
      have : max (Nat.ceil D_min) (Nat.ceil D₂) < D := lt_of_le_of_lt (le_max_right _ _) hgt
      exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) this)
    have hDmin_le : D_min ≤ (D : ℝ) := le_trans (Nat.le_ceil D_min) (by exact_mod_cast h1)
    have hD2_le : D₂ ≤ (D : ℝ) := le_trans (Nat.le_ceil D₂) (by exact_mod_cast h2)
    have hχN : χ (-((p * m * m : ℕ) : ℤ)) = 1 := by
      rw [part1 p m χ hmul hneg hm, hpm1]
      norm_num
    have hlt := hμ1 hχN hDmin_le
    have hgt' := hD₂ (D : ℝ) hD2_le
    linarith

end OMA.S_mo_391092.Proof

theorem OMA.solution : type_of% @OMA.S_mo_391092.main :=
  ⟨OMA.S_mo_391092.Proof.part1,
   OMA.S_mo_391092.Proof.part2,
   OMA.S_mo_391092.Proof.part3,
   OMA.S_mo_391092.Proof.part4,
   OMA.S_mo_391092.Proof.part5⟩
