import OMAStatements.S_mo_268090_c2

namespace OMA.S_mo_268090_c2.Proof

open Classical Polynomial

/-! ### Part (ii) & Part (i): Totally real biquadratic field `ℚ(√2, √3)` -/

private lemma rat_sq_ne_of_not_sq {d : ℕ} (hd : ∀ n : ℕ, n * n ≠ d) (q : ℚ) :
    q ^ 2 ≠ (d : ℚ) := by
  intro h
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q.num : ℚ) ^ 2 = (d : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow] at h
    exact (div_eq_iff (pow_ne_zero 2 hden0)).mp h
  have h2 : q.num ^ 2 = (d : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
  have h3 : q.num.natAbs * q.num.natAbs = d * (q.den * q.den) := by
    have h2' : ((q.num.natAbs * q.num.natAbs : ℕ) : ℤ) = ((d * (q.den * q.den) : ℕ) : ℤ) := by
      push_cast
      rw [← sq, sq_abs, h2, sq]
    exact_mod_cast h2'
  have hdvd : q.den ∣ q.num.natAbs * q.num.natAbs := ⟨d * q.den, by linarith⟩
  have hcop : Nat.Coprime q.den (q.num.natAbs * q.num.natAbs) :=
    q.reduced.symm.mul_right q.reduced.symm
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))
  rw [hden1, mul_one, mul_one] at h3
  exact hd q.num.natAbs h3

private lemma rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 :=
  rat_sq_ne_of_not_sq (fun n hn => by
    rcases lt_or_ge n 2 with h | h
    · interval_cases n <;> norm_num at hn
    · nlinarith) q

private lemma rat_sq_ne_three (q : ℚ) : q ^ 2 ≠ 3 :=
  rat_sq_ne_of_not_sq (fun n hn => by
    rcases lt_or_ge n 2 with h | h
    · interval_cases n <;> norm_num at hn
    · nlinarith) q

private lemma rat_sq_ne_six (q : ℚ) : q ^ 2 ≠ 6 :=
  rat_sq_ne_of_not_sq (fun n hn => by
    rcases lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num at hn
    · nlinarith) q

private lemma sqrt2_ne_rat (q : ℚ) : Real.sqrt 2 ≠ (q : ℝ) := by
  intro h
  have h2 : ((q : ℝ)) ^ 2 = 2 := by rw [← h]; exact Real.sq_sqrt (by norm_num)
  exact rat_sq_ne_two q (by exact_mod_cast h2)

private lemma sqrt3_ne_rat (q : ℚ) : Real.sqrt 3 ≠ (q : ℝ) := by
  intro h
  have h3 : ((q : ℝ)) ^ 2 = 3 := by rw [← h]; exact Real.sq_sqrt (by norm_num)
  exact rat_sq_ne_three q (by exact_mod_cast h3)

private lemma biquad_lin_indep {a b c d : ℚ}
    (h : (a : ℝ) + b * Real.sqrt 2 + c * Real.sqrt 3 + d * (Real.sqrt 2 * Real.sqrt 3) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcd : c = 0 ∧ d = 0 := by
    by_contra hne
    have hden_ne : (c : ℝ) + d * Real.sqrt 2 ≠ 0 := by
      intro hz
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hz
        exact hne ⟨hz, rfl⟩
      · have hq : Real.sqrt 2 = ((-c / d : ℚ) : ℝ) := by
          push_cast
          have hdR : (d : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hd0
          field_simp [hdR]
          linarith
        exact sqrt2_ne_rat (-c / d) hq
    have hnorm_ne : c ^ 2 - 2 * d ^ 2 ≠ 0 := by
      intro hz
      by_cases hd0 : d = 0
      · subst hd0
        have hc0 : c = 0 := by nlinarith
        exact hne ⟨hc0, rfl⟩
      · have : (c / d) ^ 2 = 2 := by field_simp [hd0]; linarith
        exact rat_sq_ne_two (c / d) this
    set denom : ℚ := c ^ 2 - 2 * d ^ 2
    set u : ℚ := -(a * c - 2 * b * d) / denom
    set v : ℚ := -(b * c - a * d) / denom
    have h3eq : Real.sqrt 3 = (u : ℝ) + (v : ℝ) * Real.sqrt 2 := by
      have hfactor : ((c : ℝ) + d * Real.sqrt 2) * Real.sqrt 3 = -((a : ℝ) + b * Real.sqrt 2) := by
        linarith
      have hconj : ((c : ℝ) + d * Real.sqrt 2) * ((c : ℝ) - d * Real.sqrt 2) = (denom : ℝ) := by
        push_cast [denom]
        nlinarith [hs2]
      have hmul : (denom : ℝ) * Real.sqrt 3 =
          -((a : ℝ) + b * Real.sqrt 2) * ((c : ℝ) - d * Real.sqrt 2) := by
        calc (denom : ℝ) * Real.sqrt 3
            = ((c : ℝ) - d * Real.sqrt 2) * (((c : ℝ) + d * Real.sqrt 2) * Real.sqrt 3) := by
              rw [← mul_assoc, mul_comm ((c : ℝ) - _), hconj]
          _ = -((a : ℝ) + b * Real.sqrt 2) * ((c : ℝ) - d * Real.sqrt 2) := by
              rw [hfactor]; ring
      have hexp : -((a : ℝ) + b * Real.sqrt 2) * ((c : ℝ) - d * Real.sqrt 2) =
          (denom : ℝ) * ((u : ℝ) + (v : ℝ) * Real.sqrt 2) := by
        have hdenomR : (denom : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hnorm_ne
        push_cast [u, v]
        field_simp [hdenomR]
        ring_nf; rw [hs2]; ring
      have hdenomR : (denom : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hnorm_ne
      exact mul_left_cancel₀ hdenomR (hmul.trans hexp)
    have hsq : (3 : ℝ) = ((u ^ 2 + 2 * v ^ 2 : ℚ) : ℝ) + ((2 * u * v : ℚ) : ℝ) * Real.sqrt 2 := by
      have h1 : (Real.sqrt 3) ^ 2 = ((u : ℝ) + (v : ℝ) * Real.sqrt 2) ^ 2 := congrArg (· ^ 2) h3eq
      push_cast
      nlinarith [hs2, hs3, h1]
    have huv : u * v = 0 := by
      by_contra huv0
      have h2uvQ : 2 * u * v ≠ 0 := by
        rw [mul_assoc]
        exact mul_ne_zero (by norm_num) huv0
      have h2uv : (2 * u * v : ℝ) ≠ 0 := by exact_mod_cast h2uvQ
      have hq : Real.sqrt 2 = (((3 - (u ^ 2 + 2 * v ^ 2)) / (2 * u * v) : ℚ) : ℝ) := by
        push_cast
        have h2uv' : (2 : ℝ) * (u : ℝ) * (v : ℝ) ≠ 0 := by exact_mod_cast h2uvQ
        rw [eq_div_iff h2uv']
        push_cast at hsq
        linarith
      exact sqrt2_ne_rat _ hq
    rcases mul_eq_zero.mp huv with hu0 | hv0
    · rw [hu0] at hsq
      have hv2 : (2 * v) ^ 2 = 6 := by
        have h3' : (3 : ℚ) = 2 * v ^ 2 := by
          have : (3 : ℝ) = ((2 * v ^ 2 : ℚ) : ℝ) := by simpa using hsq
          exact_mod_cast this
        linarith
      exact rat_sq_ne_six (2 * v) hv2
    · rw [hv0] at hsq
      have hu2 : u ^ 2 = 3 := by
        have : (3 : ℝ) = ((u ^ 2 : ℚ) : ℝ) := by simpa using hsq
        exact_mod_cast this.symm
      exact rat_sq_ne_three u hu2
  rcases hcd with ⟨rfl, rfl⟩
  simp only [Rat.cast_zero, zero_mul, add_zero] at h
  have hb : b = 0 := by
    by_contra hb0
    have hq : Real.sqrt 2 = ((-a / b : ℚ) : ℝ) := by
      push_cast
      have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb0
      field_simp [hbR]
      linarith
    exact sqrt2_ne_rat (-a / b) hq
  subst hb
  simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
  exact ⟨h, rfl, rfl, rfl⟩

private def biquadField : IntermediateField ℚ ℝ where
  carrier := {x : ℝ | ∃ a b c d : ℚ, x = a + b * Real.sqrt 2 + c * Real.sqrt 3 + d * (Real.sqrt 2 * Real.sqrt 3)}
  zero_mem' := ⟨0, 0, 0, 0, by simp⟩
  one_mem' := ⟨1, 0, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, by push_cast; ring⟩
  mul_mem' := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rintro _ _ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
    refine ⟨a₁ * a₂ + 2 * b₁ * b₂ + 3 * c₁ * c₂ + 6 * d₁ * d₂,
      a₁ * b₂ + b₁ * a₂ + 3 * c₁ * d₂ + 3 * d₁ * c₂,
      a₁ * c₂ + c₁ * a₂ + 2 * b₁ * d₂ + 2 * d₁ * b₂,
      a₁ * d₂ + d₁ * a₂ + b₁ * c₂ + c₁ * b₂, ?_⟩
    push_cast
    ring_nf; rw [hs2, hs3]; ring
  inv_mem' := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rintro x ⟨a, b, c, d, rfl⟩
    by_cases hx : (a : ℝ) + b * Real.sqrt 2 + c * Real.sqrt 3 + d * (Real.sqrt 2 * Real.sqrt 3) = 0
    · rw [hx, inv_zero]; exact ⟨0, 0, 0, 0, by simp⟩
    · set u : ℚ := a ^ 2 - 2 * b ^ 2 + 3 * c ^ 2 - 6 * d ^ 2
      set v : ℚ := 2 * a * c - 4 * b * d
      set N : ℚ := u ^ 2 - 3 * v ^ 2
      have hN : N ≠ 0 := by
        intro hN0
        have hv0 : v = 0 := by
          by_contra hv
          have : (u / v) ^ 2 = 3 := by field_simp [hv]; linarith [hN0]
          exact rat_sq_ne_three (u / v) this
        have hu0 : u = 0 := by nlinarith [hN0, hv0]
        set y : ℝ := a - b * Real.sqrt 2 + c * Real.sqrt 3 - d * (Real.sqrt 2 * Real.sqrt 3)
        have hxy : ((a : ℝ) + b * Real.sqrt 2 + c * Real.sqrt 3 + d * (Real.sqrt 2 * Real.sqrt 3)) * y =
            (u : ℝ) + (v : ℝ) * Real.sqrt 3 := by
          push_cast [u, v, y]
          ring_nf; rw [hs2, hs3]; ring
        rw [hu0, hv0] at hxy
        simp only [Rat.cast_zero, zero_mul, add_zero, mul_eq_zero] at hxy
        rcases hxy with hx0 | hy0
        · exact hx hx0
        · have hy0' : (a : ℝ) + (-b : ℚ) * Real.sqrt 2 + c * Real.sqrt 3 +
              (-d : ℚ) * (Real.sqrt 2 * Real.sqrt 3) = 0 := by
            push_cast; linarith
          obtain ⟨ha0, hb0, hc0, hd0⟩ := biquad_lin_indep hy0'
          have hb0' : b = 0 := by linarith
          have hd0' : d = 0 := by linarith
          apply hx
          rw [ha0, hb0', hc0, hd0']
          simp
      refine ⟨(a * u - 3 * c * v) / N, (-b * u + 3 * d * v) / N,
        (c * u - a * v) / N, (-d * u + b * v) / N, ?_⟩
      have hNR : (N : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hN
      apply inv_eq_of_mul_eq_one_right
      have hprod : ((a : ℝ) + b * Real.sqrt 2 + c * Real.sqrt 3 + d * (Real.sqrt 2 * Real.sqrt 3)) *
          (((a * u - 3 * c * v : ℚ) : ℝ) + ((-b * u + 3 * d * v : ℚ) : ℝ) * Real.sqrt 2 +
            ((c * u - a * v : ℚ) : ℝ) * Real.sqrt 3 +
            ((-d * u + b * v : ℚ) : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) = (N : ℝ) := by
        push_cast [N, u, v]
        ring_nf; rw [hs2, hs3]; ring
      calc ((a : ℝ) + b * Real.sqrt 2 + c * Real.sqrt 3 + d * (Real.sqrt 2 * Real.sqrt 3)) *
            (((a * u - 3 * c * v) / N : ℚ) + ((-b * u + 3 * d * v) / N : ℚ) * Real.sqrt 2 +
              ((c * u - a * v) / N : ℚ) * Real.sqrt 3 +
              ((-d * u + b * v) / N : ℚ) * (Real.sqrt 2 * Real.sqrt 3))
          = ((a : ℝ) + b * Real.sqrt 2 + c * Real.sqrt 3 + d * (Real.sqrt 2 * Real.sqrt 3)) *
              (((a * u - 3 * c * v : ℚ) : ℝ) + ((-b * u + 3 * d * v : ℚ) : ℝ) * Real.sqrt 2 +
                ((c * u - a * v : ℚ) : ℝ) * Real.sqrt 3 +
                ((-d * u + b * v : ℚ) : ℝ) * (Real.sqrt 2 * Real.sqrt 3)) / (N : ℝ) := by
            push_cast; ring
        _ = (N : ℝ) / (N : ℝ) := by rw [hprod]
        _ = 1 := div_self hNR
  algebraMap_mem' := fun q => ⟨q, 0, 0, 0, by simp⟩

private abbrev Biquad : Type := ↥biquadField

private noncomputable def bqR2 : Biquad := ⟨Real.sqrt 2, ⟨0, 1, 0, 0, by simp⟩⟩
private noncomputable def bqR3 : Biquad := ⟨Real.sqrt 3, ⟨0, 0, 1, 0, by simp⟩⟩

private lemma bqR2_sq : bqR2 ^ 2 = 2 := by
  apply Subtype.ext
  change Real.sqrt 2 ^ 2 = 2
  exact Real.sq_sqrt (by norm_num)

private lemma bqR3_sq : bqR3 ^ 2 = 3 := by
  apply Subtype.ext
  change Real.sqrt 3 ^ 2 = 3
  exact Real.sq_sqrt (by norm_num)

private lemma biquad_eq_iff {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℚ} :
    ((a₁ : ℝ) + b₁ * Real.sqrt 2 + c₁ * Real.sqrt 3 + d₁ * (Real.sqrt 2 * Real.sqrt 3) =
      (a₂ : ℝ) + b₂ * Real.sqrt 2 + c₂ * Real.sqrt 3 + d₂ * (Real.sqrt 2 * Real.sqrt 3)) ↔
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  constructor
  · intro h
    have h0 : ((a₁ - a₂ : ℚ) : ℝ) + (b₁ - b₂ : ℚ) * Real.sqrt 2 +
        (c₁ - c₂ : ℚ) * Real.sqrt 3 + (d₁ - d₂ : ℚ) * (Real.sqrt 2 * Real.sqrt 3) = 0 := by
      push_cast; linarith
    obtain ⟨ha, hb, hc, hd⟩ := biquad_lin_indep h0
    exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_eq_zero.mp hc, sub_eq_zero.mp hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private noncomputable def biquadLinearEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] Biquad :=
  LinearEquiv.ofBijective
    ({ toFun := fun v =>
        ⟨(v 0 : ℝ) + (v 1 : ℝ) * Real.sqrt 2 + (v 2 : ℝ) * Real.sqrt 3 +
            (v 3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3),
          ⟨v 0, v 1, v 2, v 3, rfl⟩⟩
       map_add' := fun v w => by
         apply Subtype.ext
         change _ = ((v 0 : ℝ) + v 1 * Real.sqrt 2 + v 2 * Real.sqrt 3 + v 3 * (Real.sqrt 2 * Real.sqrt 3)) +
           ((w 0 : ℝ) + w 1 * Real.sqrt 2 + w 2 * Real.sqrt 3 + w 3 * (Real.sqrt 2 * Real.sqrt 3))
         simp only [Pi.add_apply]
         push_cast; ring
       map_smul' := fun q v => by
         apply Subtype.ext
         change _ = (q : ℝ) * ((v 0 : ℝ) + v 1 * Real.sqrt 2 + v 2 * Real.sqrt 3 + v 3 * (Real.sqrt 2 * Real.sqrt 3))
         simp only [Pi.smul_apply, smul_eq_mul]
         push_cast; ring } : (Fin 4 → ℚ) →ₗ[ℚ] Biquad)
    ⟨fun v w h => by
      have h' : (v 0 : ℝ) + v 1 * Real.sqrt 2 + v 2 * Real.sqrt 3 +
          v 3 * (Real.sqrt 2 * Real.sqrt 3) =
          (w 0 : ℝ) + w 1 * Real.sqrt 2 + w 2 * Real.sqrt 3 +
          w 3 * (Real.sqrt 2 * Real.sqrt 3) := congrArg Subtype.val h
      obtain ⟨h0, h1, h2, h3⟩ := biquad_eq_iff.mp h'
      ext i
      fin_cases i <;> assumption,
     fun ⟨x, a, b, c, d, hx⟩ => ⟨![a, b, c, d], by apply Subtype.ext; exact hx.symm⟩⟩

private lemma biquadLinearEquiv_val (v : Fin 4 → ℚ) :
    ((biquadLinearEquiv v : Biquad) : ℝ) =
      (v 0 : ℝ) + (v 1 : ℝ) * Real.sqrt 2 + (v 2 : ℝ) * Real.sqrt 3 +
        (v 3 : ℝ) * (Real.sqrt 2 * Real.sqrt 3) := rfl

private lemma biquad_finiteDimensional : FiniteDimensional ℚ Biquad :=
  Module.Finite.equiv biquadLinearEquiv

private lemma biquad_isSplittingField :
    Polynomial.IsSplittingField ℚ Biquad ((X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ))) := by
  refine ⟨?_, ?_⟩
  · have hmap : ((X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ))).map (algebraMap ℚ Biquad) =
        (X - C bqR2) * (X - C (-bqR2)) * ((X - C bqR3) * (X - C (-bqR3))) := by
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C]
      have h2 : (X - C bqR2) * (X - C (-bqR2)) = X ^ 2 - C (2 : Biquad) := by
        rw [map_neg, sub_neg_eq_add, mul_comm, ← sq_sub_sq, ← map_pow, bqR2_sq]
      have h3 : (X - C bqR3) * (X - C (-bqR3)) = X ^ 2 - C (3 : Biquad) := by
        rw [map_neg, sub_neg_eq_add, mul_comm, ← sq_sub_sq, ← map_pow, bqR3_sq]
      rw [h2, h3]
      simp only [map_ofNat]
    rw [hmap]
    exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
      ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _))
  · rw [eq_top_iff]
    rintro ⟨x, a, b, c, d, hx⟩ _
    have hp_ne : ((X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ))).map (algebraMap ℚ Biquad) ≠ 0 := by
      intro h0
      have h0' : (X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ)) = 0 :=
        Polynomial.map_injective (algebraMap ℚ Biquad) (algebraMap ℚ Biquad).injective (by simpa using h0)
      have hev := congrArg (Polynomial.eval 0) h0'
      norm_num at hev
    have hr2_mem : bqR2 ∈ Polynomial.rootSet ((X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ))) Biquad := by
      rw [Polynomial.mem_rootSet_of_ne]
      · simp [bqR2_sq]
      · intro h0; have := congrArg (Polynomial.eval 0) h0; norm_num at this
    have hr3_mem : bqR3 ∈ Polynomial.rootSet ((X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ))) Biquad := by
      rw [Polynomial.mem_rootSet_of_ne]
      · simp [bqR3_sq]
      · intro h0; have := congrArg (Polynomial.eval 0) h0; norm_num at this
    have hr2A : bqR2 ∈ Algebra.adjoin ℚ (Polynomial.rootSet ((X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ))) Biquad) :=
      Algebra.subset_adjoin hr2_mem
    have hr3A : bqR3 ∈ Algebra.adjoin ℚ (Polynomial.rootSet ((X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ))) Biquad) :=
      Algebra.subset_adjoin hr3_mem
    have heq : (⟨x, ⟨a, b, c, d, hx⟩⟩ : Biquad) =
        algebraMap ℚ Biquad a + algebraMap ℚ Biquad b * bqR2 +
        algebraMap ℚ Biquad c * bqR3 + algebraMap ℚ Biquad d * (bqR2 * bqR3) := by
      apply Subtype.ext
      exact hx
    rw [heq]
    exact add_mem (add_mem (add_mem (Subalgebra.algebraMap_mem _ _)
      (mul_mem (Subalgebra.algebraMap_mem _ _) hr2A))
      (mul_mem (Subalgebra.algebraMap_mem _ _) hr3A))
      (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem hr2A hr3A))

private lemma biquad_isGalois : IsGalois ℚ Biquad := by
  have : FiniteDimensional ℚ Biquad := biquad_finiteDimensional
  have : Polynomial.IsSplittingField ℚ Biquad ((X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ))) :=
    biquad_isSplittingField
  exact { to_isSeparable := inferInstance
          to_normal := Normal.of_isSplittingField ((X ^ 2 - C (2 : ℚ)) * (X ^ 2 - C (3 : ℚ))) }

private lemma biquad_totally_real (φ : Biquad →ₐ[ℚ] ℂ) (x : Biquad) : (φ x).im = 0 := by
  have him_sq : ∀ (z : ℂ) (r : ℝ), 0 < r → z ^ 2 = (r : ℂ) → z.im = 0 := by
    intro z r hr hsq
    have him : (z ^ 2).im = 0 := by rw [hsq]; simp
    have hre : (z ^ 2).re = r := by rw [hsq]; simp
    rw [sq, Complex.mul_im] at him
    rw [sq, Complex.mul_re] at hre
    by_contra hne
    have hre0 : z.re = 0 := (mul_eq_zero.mp (by linarith : z.re * z.im = 0)).resolve_right hne
    rw [hre0] at hre
    nlinarith
  have hr2_im : (φ bqR2).im = 0 := by
    apply him_sq (φ bqR2) 2 (by norm_num)
    rw [← map_pow, bqR2_sq]
    exact map_ofNat φ 2
  have hr3_im : (φ bqR3).im = 0 := by
    apply him_sq (φ bqR3) 3 (by norm_num)
    rw [← map_pow, bqR3_sq]
    exact map_ofNat φ 3
  have hq_im : ∀ q : ℚ, (algebraMap ℚ ℂ q).im = 0 := fun q => Complex.ratCast_im q
  rcases x with ⟨x, a, b, c, d, hx⟩
  have heq : (⟨x, ⟨a, b, c, d, hx⟩⟩ : Biquad) =
      algebraMap ℚ Biquad a + algebraMap ℚ Biquad b * bqR2 +
      algebraMap ℚ Biquad c * bqR3 + algebraMap ℚ Biquad d * (bqR2 * bqR3) := by
    apply Subtype.ext; exact hx
  rw [heq]
  simp only [map_add, map_mul, AlgHom.commutes, Complex.add_im, Complex.mul_im,
    hq_im, hr2_im, hr3_im, mul_zero, zero_mul, add_zero]

private noncomputable def bqSigma : Biquad ≃ₐ[ℚ] Biquad := by
  let f : Biquad → Biquad := fun x =>
    let v := biquadLinearEquiv.symm x
    biquadLinearEquiv ![v 0, -v 1, v 2, -v 3]
  have hf_val : ∀ a b c d : ℚ,
      (f (biquadLinearEquiv ![a, b, c, d]) : ℝ) =
        a - b * Real.sqrt 2 + c * Real.sqrt 3 - d * (Real.sqrt 2 * Real.sqrt 3) := by
    intro a b c d
    simp only [f, LinearEquiv.symm_apply_apply, biquadLinearEquiv_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  have hf_invol : ∀ x : Biquad, f (f x) = x := by
    intro x
    obtain ⟨v, rfl⟩ := biquadLinearEquiv.surjective x
    have hv : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
    rw [hv]
    apply Subtype.ext
    simp only [f, LinearEquiv.symm_apply_apply]
    have h2 : ![(v 0), -(-v 1), v 2, -(-v 3)] = ![v 0, v 1, v 2, v 3] := by
      ext i; fin_cases i <;> simp
    simp
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let fHom : Biquad →ₐ[ℚ] Biquad :=
    { toFun := f
      map_one' := by
        have h1 : (1 : Biquad) = biquadLinearEquiv ![1, 0, 0, 0] := by
          apply Subtype.ext; rw [biquadLinearEquiv_val]; simp
        rw [h1]
        apply Subtype.ext
        rw [hf_val, biquadLinearEquiv_val]; simp
      map_mul' := fun x y => by
        obtain ⟨v, rfl⟩ := biquadLinearEquiv.surjective x
        obtain ⟨w, rfl⟩ := biquadLinearEquiv.surjective y
        have hv : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
        have hw : w = ![w 0, w 1, w 2, w 3] := by ext i; fin_cases i <;> rfl
        rw [hv, hw]
        set a₁ := v 0; set b₁ := v 1; set c₁ := v 2; set d₁ := v 3
        set a₂ := w 0; set b₂ := w 1; set c₂ := w 2; set d₂ := w 3
        have hprod : biquadLinearEquiv ![a₁, b₁, c₁, d₁] * biquadLinearEquiv ![a₂, b₂, c₂, d₂] =
            biquadLinearEquiv ![a₁ * a₂ + 2 * b₁ * b₂ + 3 * c₁ * c₂ + 6 * d₁ * d₂,
              a₁ * b₂ + b₁ * a₂ + 3 * c₁ * d₂ + 3 * d₁ * c₂,
              a₁ * c₂ + c₁ * a₂ + 2 * b₁ * d₂ + 2 * d₁ * b₂,
              a₁ * d₂ + d₁ * a₂ + b₁ * c₂ + c₁ * b₂] := by
          apply Subtype.ext
          change ((biquadLinearEquiv ![a₁, b₁, c₁, d₁] : Biquad) : ℝ) *
            ((biquadLinearEquiv ![a₂, b₂, c₂, d₂] : Biquad) : ℝ) = _
          simp only [biquadLinearEquiv_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          push_cast; ring_nf; rw [hs2, hs3]; ring
        rw [hprod]
        apply Subtype.ext
        rw [hf_val]
        change _ = (f (biquadLinearEquiv ![a₁, b₁, c₁, d₁]) : ℝ) *
          (f (biquadLinearEquiv ![a₂, b₂, c₂, d₂]) : ℝ)
        rw [hf_val, hf_val]
        push_cast; ring_nf; rw [hs2, hs3]; ring
      map_zero' := by
        have h0 : (0 : Biquad) = biquadLinearEquiv ![0, 0, 0, 0] := by
          apply Subtype.ext; rw [biquadLinearEquiv_val]; simp
        rw [h0]; apply Subtype.ext; rw [hf_val, biquadLinearEquiv_val]; simp
      map_add' := fun x y => by
        obtain ⟨v, rfl⟩ := biquadLinearEquiv.surjective x
        obtain ⟨w, rfl⟩ := biquadLinearEquiv.surjective y
        have hv : v = ![v 0, v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
        have hw : w = ![w 0, w 1, w 2, w 3] := by ext i; fin_cases i <;> rfl
        rw [hv, hw]
        have hsum : biquadLinearEquiv ![v 0, v 1, v 2, v 3] + biquadLinearEquiv ![w 0, w 1, w 2, w 3] =
            biquadLinearEquiv ![v 0 + w 0, v 1 + w 1, v 2 + w 2, v 3 + w 3] := by
          apply Subtype.ext
          change ((biquadLinearEquiv ![v 0, v 1, v 2, v 3] : Biquad) : ℝ) +
            ((biquadLinearEquiv ![w 0, w 1, w 2, w 3] : Biquad) : ℝ) = _
          simp only [biquadLinearEquiv_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          push_cast; ring
        rw [hsum]
        apply Subtype.ext
        rw [hf_val]
        change _ = (f (biquadLinearEquiv ![v 0, v 1, v 2, v 3]) : ℝ) +
          (f (biquadLinearEquiv ![w 0, w 1, w 2, w 3]) : ℝ)
        rw [hf_val, hf_val]; push_cast; ring
      commutes' := fun q => by
        have hq : algebraMap ℚ Biquad q = biquadLinearEquiv ![q, 0, 0, 0] := by
          apply Subtype.ext; rw [biquadLinearEquiv_val]; simp
        rw [hq]; apply Subtype.ext; rw [hf_val, biquadLinearEquiv_val]; simp }
  exact AlgEquiv.ofAlgHom fHom fHom (AlgHom.ext hf_invol) (AlgHom.ext hf_invol)

private lemma bqSigma_apply_vec (a b c d : ℚ) :
    ((bqSigma (biquadLinearEquiv ![a, b, c, d]) : Biquad) : ℝ) =
      a - b * Real.sqrt 2 + c * Real.sqrt 3 - d * (Real.sqrt 2 * Real.sqrt 3) := by
  change ((biquadLinearEquiv
    ![(biquadLinearEquiv.symm (biquadLinearEquiv ![a, b, c, d])) 0,
      -(biquadLinearEquiv.symm (biquadLinearEquiv ![a, b, c, d])) 1,
      (biquadLinearEquiv.symm (biquadLinearEquiv ![a, b, c, d])) 2,
      -(biquadLinearEquiv.symm (biquadLinearEquiv ![a, b, c, d])) 3] : Biquad) : ℝ) = _
  simp only [LinearEquiv.symm_apply_apply, biquadLinearEquiv_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

private lemma bqSigma_r2 : bqSigma bqR2 = -bqR2 := by
  have h : bqR2 = biquadLinearEquiv ![0, 1, 0, 0] := by
    apply Subtype.ext; rw [biquadLinearEquiv_val]; simp [bqR2]
  rw [h]; apply Subtype.ext
  rw [bqSigma_apply_vec]
  change _ = -((biquadLinearEquiv ![0, 1, 0, 0] : Biquad) : ℝ)
  rw [biquadLinearEquiv_val]; simp

private lemma bqSigma_r3 : bqSigma bqR3 = bqR3 := by
  have h : bqR3 = biquadLinearEquiv ![0, 0, 1, 0] := by
    apply Subtype.ext; rw [biquadLinearEquiv_val]; simp [bqR3]
  rw [h]; apply Subtype.ext
  rw [bqSigma_apply_vec, biquadLinearEquiv_val]; simp

private lemma bqSigma_mul_self : bqSigma * bqSigma = 1 := by
  apply AlgEquiv.ext
  intro x
  change bqSigma (bqSigma x) = x
  have h1 : bqSigma bqR2 = -bqR2 := bqSigma_r2
  have h2 : bqSigma bqR3 = bqR3 := bqSigma_r3
  rcases x with ⟨x, a, b, c, d, hx⟩
  have heq : (⟨x, ⟨a, b, c, d, hx⟩⟩ : Biquad) =
      algebraMap ℚ Biquad a + algebraMap ℚ Biquad b * bqR2 +
      algebraMap ℚ Biquad c * bqR3 + algebraMap ℚ Biquad d * (bqR2 * bqR3) := by
    apply Subtype.ext; exact hx
  rw [heq]
  simp only [map_add, map_mul, AlgEquiv.commutes, h1, h2, map_neg, neg_neg]

private lemma bqSigma_ne_one : bqSigma ≠ 1 := by
  intro h
  have h1 : bqSigma bqR2 = bqR2 := by rw [h]; rfl
  rw [bqSigma_r2] at h1
  have h2 : (2 : ℝ) * Real.sqrt 2 = 0 := by
    have := congrArg Subtype.val h1
    change -Real.sqrt 2 = Real.sqrt 2 at this
    linarith
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

private lemma biquad_adjoin_of_r2_r3 {x : Biquad}
    (hr2 : bqR2 ∈ Algebra.adjoin ℚ ({x} : Set Biquad))
    (hr3 : bqR3 ∈ Algebra.adjoin ℚ ({x} : Set Biquad)) :
    Algebra.adjoin ℚ ({x} : Set Biquad) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨y, a, b, c, d, hy⟩ _
  have heq : (⟨y, ⟨a, b, c, d, hy⟩⟩ : Biquad) =
      algebraMap ℚ Biquad a + algebraMap ℚ Biquad b * bqR2 +
      algebraMap ℚ Biquad c * bqR3 + algebraMap ℚ Biquad d * (bqR2 * bqR3) := by
    apply Subtype.ext; exact hy
  rw [heq]
  exact add_mem (add_mem (add_mem (Subalgebra.algebraMap_mem _ _)
    (mul_mem (Subalgebra.algebraMap_mem _ _) hr2))
    (mul_mem (Subalgebra.algebraMap_mem _ _) hr3))
    (mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem hr2 hr3))

private theorem part2_totally_real :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K) (_ : IsGalois ℚ K),
      (∀ (φ : K →ₐ[ℚ] ℂ) (x : K), (φ x).im = 0) ∧
      ∃ (H : Subgroup (K ≃ₐ[ℚ] K)) (_ : Fintype H),
        (∃ α : K, Algebra.adjoin ℚ {α} = ⊤ ∧
          (minpoly ℚ (∏ h : H, (h : K ≃ₐ[ℚ] K) α)).natDegree <
            (minpoly ℚ (∑ h : H, (h : K ≃ₐ[ℚ] K) α)).natDegree) ∧
        (∃ β : K, Algebra.adjoin ℚ {β} = ⊤ ∧
          (minpoly ℚ (∑ h : H, (h : K ≃ₐ[ℚ] K) β)).natDegree <
            (minpoly ℚ (∏ h : H, (h : K ≃ₐ[ℚ] K) β)).natDegree) := by
  have : FiniteDimensional ℚ Biquad := biquad_finiteDimensional
  have : IsGalois ℚ Biquad := biquad_isGalois
  let H : Subgroup (Biquad ≃ₐ[ℚ] Biquad) :=
    { carrier := {1, bqSigma}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [bqSigma_mul_self]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
        rcases ha with rfl | rfl
        · simp
        · right; exact inv_eq_of_mul_eq_one_right bqSigma_mul_self }
  have hmemH : ∀ g : Biquad ≃ₐ[ℚ] Biquad, g ∈ ({1, bqSigma} : Finset _) ↔ g ∈ H := by
    intro g; simp [H]
  refine ⟨Biquad, inferInstance, inferInstance, biquad_finiteDimensional, biquad_isGalois,
    biquad_totally_real, H, inferInstance, ?_, ?_⟩
  · -- Witness `α = bqR3 + bqR2`: `Nm_H α = 1` (deg 1), `Tr_H α = 2 * bqR3` (deg ≥ 2).
    refine ⟨bqR3 + bqR2, ?_, ?_⟩
    · have hα : bqR3 + bqR2 ∈ Algebra.adjoin ℚ ({bqR3 + bqR2} : Set Biquad) :=
        Algebra.subset_adjoin rfl
      have hα3 : (bqR3 + bqR2) ^ 3 = algebraMap ℚ Biquad 9 * (bqR3 + bqR2) +
          algebraMap ℚ Biquad 2 * bqR2 := by
        have h2 : bqR2 ^ 2 = 2 := bqR2_sq
        have h3 : bqR3 ^ 2 = 3 := bqR3_sq
        simp only [map_ofNat]
        calc (bqR3 + bqR2) ^ 3
            = bqR3 ^ 2 * bqR3 + 3 * bqR3 ^ 2 * bqR2 + 3 * bqR3 * bqR2 ^ 2 + bqR2 ^ 2 * bqR2 := by ring
          _ = 3 * bqR3 + 3 * 3 * bqR2 + 3 * bqR3 * 2 + 2 * bqR2 := by rw [h2, h3]
          _ = 9 * (bqR3 + bqR2) + 2 * bqR2 := by ring
      have hr2_mem : bqR2 ∈ Algebra.adjoin ℚ ({bqR3 + bqR2} : Set Biquad) := by
        have hsub : (bqR3 + bqR2) ^ 3 - algebraMap ℚ Biquad 9 * (bqR3 + bqR2) ∈
            Algebra.adjoin ℚ ({bqR3 + bqR2} : Set Biquad) :=
          sub_mem (pow_mem hα 3) (mul_mem (Subalgebra.algebraMap_mem _ _) hα)
        have hmul := mul_mem (Subalgebra.algebraMap_mem (Algebra.adjoin ℚ ({bqR3 + bqR2} : Set Biquad)) (1 / 2 : ℚ)) hsub
        have heq : algebraMap ℚ Biquad (1 / 2 : ℚ) *
            ((bqR3 + bqR2) ^ 3 - algebraMap ℚ Biquad 9 * (bqR3 + bqR2)) = bqR2 := by
          rw [hα3]; simp only [add_sub_cancel_left]; rw [← mul_assoc, ← map_mul]; norm_num
        rwa [heq] at hmul
      have hr3_mem : bqR3 ∈ Algebra.adjoin ℚ ({bqR3 + bqR2} : Set Biquad) := by
        have hsub := sub_mem hα hr2_mem
        simpa using hsub
      exact biquad_adjoin_of_r2_r3 hr2_mem hr3_mem
    · have hp : (∏ h : H, (h : Biquad ≃ₐ[ℚ] Biquad) (bqR3 + bqR2)) = 1 := by
        rw [← Finset.prod_subtype ({1, bqSigma} : Finset _) hmemH (fun h : Biquad ≃ₐ[ℚ] Biquad => h (bqR3 + bqR2)),
          Finset.prod_pair (Ne.symm bqSigma_ne_one)]
        simp only [AlgEquiv.one_apply, map_add, bqSigma_r2, bqSigma_r3]
        calc (bqR3 + bqR2) * (bqR3 + -bqR2) = bqR3 ^ 2 - bqR2 ^ 2 := by ring
          _ = 3 - 2 := by rw [bqR3_sq, bqR2_sq]
          _ = 1 := by norm_num
      have hs : (∑ h : H, (h : Biquad ≃ₐ[ℚ] Biquad) (bqR3 + bqR2)) = 2 * bqR3 := by
        rw [← Finset.sum_subtype ({1, bqSigma} : Finset _) hmemH (fun h : Biquad ≃ₐ[ℚ] Biquad => h (bqR3 + bqR2)),
          Finset.sum_pair (Ne.symm bqSigma_ne_one)]
        simp only [AlgEquiv.one_apply, map_add, bqSigma_r2, bqSigma_r3]
        ring
      rw [hp, hs]
      have e1 : (minpoly ℚ (1 : Biquad)).natDegree = 1 :=
        minpoly.natDegree_eq_one_iff.mpr ⟨1, by simp⟩
      have e2 : (minpoly ℚ (2 * bqR3 : Biquad)).natDegree ≠ 1 := by
        intro h1
        obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h1
        have hv := congrArg Subtype.val hq
        change (q : ℝ) = 2 * Real.sqrt 3 at hv
        exact sqrt3_ne_rat (q / 2) (by push_cast; linarith)
      have e3 : 0 < (minpoly ℚ (2 * bqR3 : Biquad)).natDegree :=
        minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)
      omega
  · -- Witness `β = 1 + bqR2 + bqR2 * bqR3`: `Tr_H β = 2` (deg 1), `Nm_H β = -7 - 4 * bqR3` (deg ≥ 2).
    refine ⟨1 + bqR2 + bqR2 * bqR3, ?_, ?_⟩
    · have hβ : 1 + bqR2 + bqR2 * bqR3 ∈ Algebra.adjoin ℚ ({1 + bqR2 + bqR2 * bqR3} : Set Biquad) :=
        Algebra.subset_adjoin rfl
      have hγ : bqR2 + bqR2 * bqR3 ∈ Algebra.adjoin ℚ ({1 + bqR2 + bqR2 * bqR3} : Set Biquad) := by
        have hsub := sub_mem hβ (one_mem _)
        have heq : 1 + bqR2 + bqR2 * bqR3 - 1 = bqR2 + bqR2 * bqR3 := by ring
        rwa [heq] at hsub
      have hγsq : (bqR2 + bqR2 * bqR3) ^ 2 = algebraMap ℚ Biquad 8 + algebraMap ℚ Biquad 4 * bqR3 := by
        simp only [map_ofNat]
        calc (bqR2 + bqR2 * bqR3) ^ 2
            = bqR2 ^ 2 + 2 * bqR2 ^ 2 * bqR3 + bqR2 ^ 2 * bqR3 ^ 2 := by ring
          _ = 2 + 2 * 2 * bqR3 + 2 * 3 := by rw [bqR2_sq, bqR3_sq]
          _ = 8 + 4 * bqR3 := by ring
      have hr3_mem : bqR3 ∈ Algebra.adjoin ℚ ({1 + bqR2 + bqR2 * bqR3} : Set Biquad) := by
        have hsub : (bqR2 + bqR2 * bqR3) ^ 2 - algebraMap ℚ Biquad 8 ∈
            Algebra.adjoin ℚ ({1 + bqR2 + bqR2 * bqR3} : Set Biquad) :=
          sub_mem (pow_mem hγ 2) (Subalgebra.algebraMap_mem _ _)
        have hmul := mul_mem (Subalgebra.algebraMap_mem _ (1 / 4 : ℚ)) hsub
        have heq : algebraMap ℚ Biquad (1 / 4 : ℚ) *
            ((bqR2 + bqR2 * bqR3) ^ 2 - algebraMap ℚ Biquad 8) = bqR3 := by
          rw [hγsq]; simp only [add_sub_cancel_left]; rw [← mul_assoc, ← map_mul]; norm_num
        rwa [heq] at hmul
      have hr2_mem : bqR2 ∈ Algebra.adjoin ℚ ({1 + bqR2 + bqR2 * bqR3} : Set Biquad) := by
        have hmul := mul_mem (Subalgebra.algebraMap_mem _ (1 / 2 : ℚ))
          (mul_mem hγ (sub_mem hr3_mem (one_mem _)))
        have heq : algebraMap ℚ Biquad (1 / 2 : ℚ) *
            ((bqR2 + bqR2 * bqR3) * (bqR3 - 1)) = bqR2 := by
          have h1 : (bqR2 + bqR2 * bqR3) * (bqR3 - 1) = algebraMap ℚ Biquad 2 * bqR2 := by
            simp only [map_ofNat]
            calc (bqR2 + bqR2 * bqR3) * (bqR3 - 1) = bqR2 * (bqR3 ^ 2 - 1) := by ring
              _ = bqR2 * (3 - 1) := by rw [bqR3_sq]
              _ = 2 * bqR2 := by ring
          rw [h1, ← mul_assoc, ← map_mul]; norm_num
        rwa [heq] at hmul
      exact biquad_adjoin_of_r2_r3 hr2_mem hr3_mem
    · have hs : (∑ h : H, (h : Biquad ≃ₐ[ℚ] Biquad) (1 + bqR2 + bqR2 * bqR3)) = 2 := by
        rw [← Finset.sum_subtype ({1, bqSigma} : Finset _) hmemH
            (fun h : Biquad ≃ₐ[ℚ] Biquad => h (1 + bqR2 + bqR2 * bqR3)),
          Finset.sum_pair (Ne.symm bqSigma_ne_one)]
        simp only [AlgEquiv.one_apply, map_add, map_one, map_mul, bqSigma_r2, bqSigma_r3]
        ring
      have hp : (∏ h : H, (h : Biquad ≃ₐ[ℚ] Biquad) (1 + bqR2 + bqR2 * bqR3)) = -7 - 4 * bqR3 := by
        rw [← Finset.prod_subtype ({1, bqSigma} : Finset _) hmemH
            (fun h : Biquad ≃ₐ[ℚ] Biquad => h (1 + bqR2 + bqR2 * bqR3)),
          Finset.prod_pair (Ne.symm bqSigma_ne_one)]
        simp only [AlgEquiv.one_apply, map_add, map_one, map_mul, bqSigma_r2, bqSigma_r3]
        calc (1 + bqR2 + bqR2 * bqR3) * (1 + -bqR2 + -bqR2 * bqR3)
            = 1 - bqR2 ^ 2 - 2 * bqR2 ^ 2 * bqR3 - bqR2 ^ 2 * bqR3 ^ 2 := by ring
          _ = 1 - 2 - 2 * 2 * bqR3 - 2 * 3 := by rw [bqR2_sq, bqR3_sq]
          _ = -7 - 4 * bqR3 := by ring
      rw [hs, hp]
      have e1 : (minpoly ℚ (2 : Biquad)).natDegree = 1 :=
        minpoly.natDegree_eq_one_iff.mpr ⟨2, by simp⟩
      have e2 : (minpoly ℚ (-7 - 4 * bqR3 : Biquad)).natDegree ≠ 1 := by
        intro h1
        obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h1
        have hv := congrArg Subtype.val hq
        change (q : ℝ) = -7 - 4 * Real.sqrt 3 at hv
        exact sqrt3_ne_rat ((-7 - q) / 4) (by push_cast; linarith)
      have e3 : 0 < (minpoly ℚ (-7 - 4 * bqR3 : Biquad)).natDegree :=
        minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)
      omega

private theorem part1_parent :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K) (_ : IsGalois ℚ K)
      (α : K), Algebra.adjoin ℚ {α} = ⊤ ∧
      ∃ (H : Subgroup (K ≃ₐ[ℚ] K)) (_ : Fintype H),
        (minpoly ℚ (∑ h : H, (h : K ≃ₐ[ℚ] K) α)).natDegree <
          (minpoly ℚ (∏ h : H, (h : K ≃ₐ[ℚ] K) α)).natDegree := by
  obtain ⟨K, _, _, _, _, _, H, _, _, β, hβ_adj, hβ_lt⟩ := part2_totally_real
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, β, hβ_adj, H, inferInstance, hβ_lt⟩

/-! ### Part (iii): Complete classification for Question (3) -/

/-- Avoiding finitely many proper subspaces of a vector space over an infinite field. -/
private lemma exists_not_mem_finset_submodules {F E : Type*} [Field F] [Infinite F]
    [AddCommGroup E] [Module F E] (S : Finset (Submodule F E))
    (hproper : ∀ U ∈ S, U ≠ ⊤) :
    ∃ w : E, ∀ U ∈ S, w ∉ U := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert U₀ S' hnotmem ih =>
    obtain ⟨x, hx⟩ := ih fun U hU => hproper U (Finset.mem_insert_of_mem hU)
    by_cases hx0 : x ∈ U₀
    · have hU0_ne : U₀ ≠ ⊤ := hproper U₀ (Finset.mem_insert_self _ _)
      have hy_ex : ∃ y : E, y ∉ U₀ := by
        by_contra hall
        push Not at hall
        apply hU0_ne
        ext z
        simp [hall z]
      obtain ⟨y, hy⟩ := hy_ex
      have hbad_fin : (⋃ U ∈ S', {t : F | y + t • x ∈ U}).Finite := by
        refine S'.finite_toSet.biUnion fun U hU => ?_
        have hsub : Set.Subsingleton {t : F | y + t • x ∈ U} := by
          intro t₁ ht₁ t₂ ht₂
          by_contra hne
          have hdiff : (t₁ - t₂) • x ∈ U := by
            have h1 : (y + t₁ • x) - (y + t₂ • x) ∈ U := U.sub_mem ht₁ ht₂
            have h2 : (y + t₁ • x) - (y + t₂ • x) = (t₁ - t₂) • x := by
              rw [sub_smul]; abel
            rwa [h2] at h1
          have hxU : x ∈ U := by
            have := U.smul_mem (t₁ - t₂)⁻¹ hdiff
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
          exact hx U hU hxU
        exact hsub.finite
      obtain ⟨t, _, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
      refine ⟨y + t • x, ?_⟩
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU'
      · intro hmem
        have hyU : y ∈ U := by
          have := U.sub_mem hmem (U.smul_mem t hx0)
          simpa using this
        exact hy hyU
      · intro hmem
        exact ht (Set.mem_biUnion hU' hmem)
    · refine ⟨x, ?_⟩
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU'
      · exact hx0
      · exact hx U hU'

private lemma adjoin_eq_top_iff_intermediateField {E K : Type*} [Field E] [Field K]
    [Algebra E K] [FiniteDimensional E K] (β : K) :
    Algebra.adjoin E ({β} : Set K) = ⊤ ↔ IntermediateField.adjoin E ({β} : Set K) = ⊤ := by
  constructor
  · intro htop
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin E ({β} : Set K) := htop ▸ trivial
    have hle : Algebra.adjoin E ({β} : Set K) ≤ (IntermediateField.adjoin E ({β} : Set K)).toSubalgebra :=
      Algebra.adjoin_le (fun y hy => IntermediateField.subset_adjoin E {β} hy)
    exact hle hx
  · intro htop
    let S : Subalgebra E K := Algebra.adjoin E ({β} : Set K)
    have hinv : ∀ x ∈ S, x⁻¹ ∈ S := by
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0, inv_zero]; exact S.zero_mem
      · let f : S →ₗ[E] S :=
          { toFun := fun y => ⟨x * y.1, S.mul_mem hx y.2⟩
            map_add' := fun y₁ y₂ => Subtype.ext (mul_add x y₁.1 y₂.1)
            map_smul' := fun c y => Subtype.ext (by
              simp only [RingHom.id_apply, Algebra.smul_def, Subalgebra.coe_mul,
                Subalgebra.coe_algebraMap]
              ring) }
        have hinj : Function.Injective f := by
          intro y₁ y₂ heq
          apply Subtype.ext
          exact mul_left_cancel₀ hx0 (congrArg Subtype.val heq)
        have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
        obtain ⟨y, hy⟩ := hsurj 1
        have hxy : x * y.1 = 1 := congrArg Subtype.val hy
        have hyeq : x⁻¹ = y.1 := inv_eq_of_mul_eq_one_right hxy
        exact hyeq ▸ y.2
    let L : IntermediateField E K :=
      { carrier := S
        mul_mem' := fun hx hy => S.mul_mem hx hy
        add_mem' := fun hx hy => S.add_mem hx hy
        inv_mem' := hinv
        algebraMap_mem' := fun e => S.algebraMap_mem e }
    have hle : IntermediateField.adjoin E ({β} : Set K) ≤ L :=
      IntermediateField.adjoin_le_iff.mpr (fun y hy => Algebra.subset_adjoin hy)
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin E ({β} : Set K) := htop ▸ trivial
    exact hle hx

private lemma intermediateField_eq_bot_of_finrank_eq_one {E K : Type*} [Field E] [Field K]
    [Algebra E K] {L : IntermediateField E K} [FiniteDimensional E L]
    (h1 : Module.finrank E L = 1) : L = ⊥ := by
  have hle : (⊥ : IntermediateField E K).toSubmodule ≤ L.toSubmodule := fun x hx => by
    obtain ⟨e, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact L.algebraMap_mem e
  have hfin_bot : Module.finrank E (⊥ : IntermediateField E K).toSubmodule = 1 := by
    change Module.finrank E (⊥ : IntermediateField E K) = 1
    exact IntermediateField.finrank_bot
  have heq : (⊥ : IntermediateField E K).toSubmodule = L.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_bot]; exact h1.symm)
  ext x
  exact (SetLike.ext_iff.mp heq x).symm

/-- Direction `←`: if every finite Galois extension of `F` has degree `1` or prime degree,
then `HasSymmetricTraceNorm F`. -/
private theorem symm_of_one_or_prime {F : Type u} [Field F]
    (hdeg : ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K],
      Module.finrank F K = 1 ∨ Nat.Prime (Module.finrank F K)) :
    HasSymmetricTraceNorm F := by
  intro K _ _ _ _ α _ H _
  have : Fintype (K ≃ₐ[F] K) := Fintype.ofFinite (K ≃ₐ[F] K)
  have hcardG : Fintype.card (K ≃ₐ[F] K) = Module.finrank F K := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F K]
  have hdvd : Fintype.card H ∣ Module.finrank F K := by
    rw [← hcardG, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card H
  have hcases : Fintype.card H = 1 ∨ Fintype.card H = Fintype.card (K ≃ₐ[F] K) := by
    rcases hdeg K with h1 | hprime
    · left; rw [h1] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
    · rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | hself
      · left; exact h1
      · right; rw [hcardG]; exact hself
  rcases hcases with hcard1 | hcardtop
  · have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
    have hHbot : ∀ h : H, (h : K ≃ₐ[F] K) = 1 := fun h =>
      congrArg Subtype.val (Subsingleton.elim h (1 : H))
    have huniq : Unique H := uniqueOfSubsingleton (1 : H)
    have hsum : (∑ h : H, (h : K ≃ₐ[F] K) α) = α := by
      rw [Fintype.sum_unique, hHbot]
      rfl
    have hprod : (∏ h : H, (h : K ≃ₐ[F] K) α) = α := by
      rw [Fintype.prod_unique, hHbot]
      rfl
    rw [hsum, hprod]
  · have hHtop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by simpa [Nat.card_eq_fintype_card] using hcardtop)
    have hfixed_mem : ∀ x : K, (∀ g : K ≃ₐ[F] K, g x = x) → x ∈ (algebraMap F K).range := by
      intro x hx
      have hx_ff : x ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K)) :=
        fun ⟨g, _⟩ => hx g
      rw [IsGalois.fixedField_top] at hx_ff
      exact IntermediateField.mem_bot.mp hx_ff
    have hsum_fixed : ∀ g : K ≃ₐ[F] K, g (∑ h : H, (h : K ≃ₐ[F] K) α) = ∑ h : H, (h : K ≃ₐ[F] K) α := by
      intro g
      rw [map_sum]
      let gH : H := ⟨g, hHtop ▸ Subgroup.mem_top g⟩
      refine Fintype.sum_equiv (Equiv.mulLeft gH) _ _ fun h => ?_
      rfl
    have hprod_fixed : ∀ g : K ≃ₐ[F] K, g (∏ h : H, (h : K ≃ₐ[F] K) α) = ∏ h : H, (h : K ≃ₐ[F] K) α := by
      intro g
      rw [map_prod]
      let gH : H := ⟨g, hHtop ▸ Subgroup.mem_top g⟩
      refine Fintype.prod_equiv (Equiv.mulLeft gH) _ _ fun h => ?_
      rfl
    have hs1 : (minpoly F (∑ h : H, (h : K ≃ₐ[F] K) α)).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr (hfixed_mem _ hsum_fixed)
    have hp1 : (minpoly F (∏ h : H, (h : K ≃ₐ[F] K) α)).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr (hfixed_mem _ hprod_fixed)
    rw [hs1, hp1]

/-- For an infinite field `F`, any finite Galois extension of composite degree breaks
`HasSymmetricTraceNorm F`. -/
private theorem not_symm_of_composite_infinite {F : Type u} [Field F] [Infinite F]
    (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (hne1 : Module.finrank F K ≠ 1) (hnp : ¬ Nat.Prime (Module.finrank F K)) :
    ¬ HasSymmetricTraceNorm F := by
  intro hsymm
  have : Fintype (K ≃ₐ[F] K) := Fintype.ofFinite (K ≃ₐ[F] K)
  set n : ℕ := Module.finrank F K
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_ge4 : 4 ≤ n := by
    by_contra hlt
    push Not at hlt
    interval_cases n
    · exact hne1 rfl
    · exact hnp Nat.prime_two
    · exact hnp Nat.prime_three
  set p : ℕ := n.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_lt : p < n := lt_of_le_of_ne (Nat.le_of_dvd hn_pos hp_dvd) fun heq => hnp (heq ▸ hp_prime)
  have hcardG : Fintype.card (K ≃ₐ[F] K) = n := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F K]
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card p (hcardG.symm ▸ hp_dvd)
  let H : Subgroup (K ≃ₐ[F] K) := Subgroup.zpowers σ
  have hcardH : Fintype.card H = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hσ_ord]
  let M : IntermediateField F K := IntermediateField.fixedField H
  have hfinMK : Module.finrank M K = p := by
    rw [IntermediateField.finrank_fixedField_eq_card H, Nat.card_eq_fintype_card, hcardH]
  -- Define `M`-linear relative trace `trH : K →ₗ[M] K`.
  let trH : K →ₗ[M] K :=
    { toFun := fun x => ∑ h : H, (h : K ≃ₐ[F] K) x
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun m x => by
        simp only [RingHom.id_apply, Algebra.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [map_mul]
        congr 1
        exact m.2 h }
  have htrH_mem_M : ∀ x : K, trH x ∈ M := by
    intro x ⟨g, hg⟩
    change g (∑ h : H, (h : K ≃ₐ[F] K) x) = ∑ h : H, (h : K ≃ₐ[F] K) x
    rw [map_sum]
    let gH : H := ⟨g, hg⟩
    refine Fintype.sum_equiv (Equiv.mulLeft gH) _ _ fun h => ?_
    rfl
  -- Dedekind's lemma gives `trH ≠ 0`, hence `∃ γ, trH γ = 1`.
  have htrH_ne_zero : ∃ x₀ : K, trH x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hli := linearIndependent_algHom_toLinearMap M K K
    let emb : H → (K →ₐ[M] K) := fun h =>
      { toRingHom := (h : K ≃ₐ[F] K).toRingHom
        commutes' := fun m => m.2 h }
    have hemb_inj : Function.Injective emb := by
      intro h₁ h₂ heq
      apply Subtype.ext
      ext x
      exact congrFun (congrArg DFunLike.coe heq) x
    have hsum0 : ∑ h : H, (1 : K) • (emb h).toLinearMap = 0 := by
      ext x
      simp only [LinearMap.sum_apply, one_smul, LinearMap.zero_apply]
      exact hall x
    have hli' := hli.comp emb hemb_inj
    have h0 := Fintype.linearIndependent_iff.mp hli' (fun _ => (1 : K)) hsum0 1
    exact one_ne_zero h0
  obtain ⟨x₀, hx₀⟩ := htrH_ne_zero
  let m₀ : M := ⟨(trH x₀)⁻¹, M.inv_mem (htrH_mem_M x₀)⟩
  let γ : K := m₀ • x₀
  have htrH_γ : trH γ = 1 := by
    rw [map_smul]
    change (trH x₀)⁻¹ * trH x₀ = 1
    exact inv_mul_cancel₀ hx₀
  -- Kernel `V := ker trH` is a nonzero `M`-subspace of `K`.
  let V : Submodule M K := LinearMap.ker trH
  have hV_nontriv : ∃ v₀ : K, v₀ ∈ V ∧ v₀ ≠ 0 := by
    by_contra hbot
    push Not at hbot
    have hker0 : V = ⊥ := by
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨hbot v, fun hv => hv ▸ V.zero_mem⟩
    have hrange_le : LinearMap.range trH ≤ (1 : Submodule M K) := by
      rintro y ⟨x, rfl⟩
      exact ⟨⟨trH x, htrH_mem_M x⟩, by simp [Algebra.smul_def]⟩
    have hrange_fin : Module.finrank M (LinearMap.range trH) ≤ 1 := by
      calc Module.finrank M (LinearMap.range trH)
          ≤ Module.finrank M (1 : Submodule M K) := Submodule.finrank_mono hrange_le
        _ ≤ 1 := by
          have h1 : (1 : Submodule M K) = Submodule.span M {(1 : K)} := by
            ext z; simp [Submodule.mem_span_singleton, Algebra.smul_def]
          rw [h1]
          exact finrank_span_le_card ({1} : Set K) |> le_trans <| by simp
    have hrn := LinearMap.finrank_range_add_finrank_ker trH
    have hker_fin : Module.finrank M (LinearMap.ker trH) = 0 := by
      change Module.finrank M V = 0; rw [hker0]; exact finrank_bot M K
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hV_nontriv
  -- Define `F`-subspace `V' = F·γ ⊔ V`.
  let V' : Submodule F K := Submodule.span F {γ} ⊔ V.restrictScalars F
  have hγ_mem_V' : γ ∈ V' := Submodule.mem_sup_left (Submodule.subset_span rfl)
  have hV_le_V' : V.restrictScalars F ≤ V' := le_sup_right
  -- Every proper intermediate field `L ≠ ⊤` intersects `V'` properly.
  have hproper_L : ∀ L : IntermediateField F K, L ≠ ⊤ →
      (L.toSubmodule.comap V'.subtype : Submodule F V') ≠ ⊤ := by
    intro L hL_ne htop
    have hV'_le : V' ≤ L.toSubmodule := by
      intro x hx
      have hmem : (⟨x, hx⟩ : V') ∈ (⊤ : Submodule F V') := trivial
      rw [← htop] at hmem
      exact hmem
    have hγL : γ ∈ L := hV'_le hγ_mem_V'
    have hVL : ∀ v ∈ V, v ∈ L := fun v hv => hV'_le (hV_le_V' hv)
    have hML : M ≤ L := by
      intro m hm
      have hmv : (⟨m, hm⟩ : M) • v₀ ∈ V := V.smul_mem ⟨m, hm⟩ hv₀_mem
      have hmvL : m * v₀ ∈ L := hVL _ hmv
      have hv0L : v₀ ∈ L := hVL v₀ hv₀_mem
      have hm_eq : m = (m * v₀) * v₀⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hv₀_ne, mul_one]
      rw [hm_eq]
      exact L.mul_mem hmvL (L.inv_mem hv0L)
    have hM_lt_L : M < L := by
      refine lt_of_le_of_ne hML fun hEq => ?_
      subst hEq
      have htr_const : ∀ m : K, m ∈ M → trH m = (p : K) * m := by
        intro m hm
        change ∑ h : H, (h : K ≃ₐ[F] K) m = (p : K) * m
        have h1 : ∀ h : H, (h : K ≃ₐ[F] K) m = m := fun h => hm h
        simp [h1, hcardH]
      have hpγ : (p : K) * γ = 1 := (htr_const γ hγL).symm.trans htrH_γ
      have hpv : (p : K) * v₀ = 0 := (htr_const v₀ (hVL v₀ hv₀_mem)).symm.trans hv₀_mem
      have hp_ne0 : (p : K) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpγ; exact zero_ne_one hpγ
      exact hv₀_ne ((mul_eq_zero.mp hpv).resolve_left hp_ne0)
    -- Since `[K : M] = p` is prime and `M < L ≤ K`, we must have `L = ⊤`.
    let L' : IntermediateField M K :=
      { carrier := L
        mul_mem' := fun hx hy => L.mul_mem hx hy
        add_mem' := fun hx hy => L.add_mem hx hy
        inv_mem' := fun {_} hx => L.inv_mem hx
        algebraMap_mem' := fun m => hML m.2 }
    have hmul : Module.finrank M L' * Module.finrank L' K = Module.finrank M K :=
      Module.finrank_mul_finrank M L' K
    rw [hfinMK] at hmul
    have hML'_gt1 : 1 < Module.finrank M L' := by
      by_contra hle
      have h1 : Module.finrank M L' = 1 := le_antisymm (not_lt.mp hle) Module.finrank_pos
      have hL'_eq : L' = ⊥ := intermediateField_eq_bot_of_finrank_eq_one h1
      apply ne_of_lt hM_lt_L
      ext x
      constructor
      · intro hx; exact hML hx
      · intro hx
        have hx' : x ∈ (⊥ : IntermediateField M K) := hL'_eq ▸ hx
        obtain ⟨m, hm⟩ := IntermediateField.mem_bot.mp hx'
        exact hm ▸ m.2
    have hL'K_eq1 : Module.finrank L' K = 1 := by
      rcases hp_prime.eq_one_or_self_of_dvd _ ⟨Module.finrank L' K, hmul.symm⟩ with h1 | hself
      · omega
      · rw [hself] at hmul
        have := Nat.eq_of_mul_eq_mul_left hp_prime.pos (hmul.trans (mul_one p).symm)
        exact this
    apply hL_ne
    rw [eq_top_iff]
    intro x _
    have hx_top : (⊤ : IntermediateField L' K) = ⊥ :=
      intermediateField_eq_bot_of_finrank_eq_one (by simpa using hL'K_eq1)
    have hx_bot : x ∈ (⊥ : IntermediateField L' K) := hx_top ▸ trivial
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx_bot
    exact hy ▸ y.2
  -- Also `V.comap V'.subtype ≠ ⊤` because `γ ∈ V' \ V`.
  have hproper_V : ((V.restrictScalars F).comap V'.subtype : Submodule F V') ≠ ⊤ := by
    intro htop
    have hmem : (⟨γ, hγ_mem_V'⟩ : V') ∈ (⊤ : Submodule F V') := trivial
    rw [← htop] at hmem
    have h0 : trH γ = 0 := hmem
    rw [htrH_γ] at h0
    exact one_ne_zero h0
  -- Finitely many intermediate fields of `K / F`.
  have : Finite (IntermediateField F K) :=
    Finite.of_equiv (Subgroup (K ≃ₐ[F] K))ᵒᵈ IsGalois.intermediateFieldEquivSubgroup.toEquiv.symm
  have : Fintype (IntermediateField F K) := Fintype.ofFinite _
  let S : Finset (Submodule F V') :=
    insert ((V.restrictScalars F).comap V'.subtype)
      ((Finset.univ.filter fun L : IntermediateField F K => L ≠ ⊤).image
        fun L => L.toSubmodule.comap V'.subtype)
  have hS_proper : ∀ U ∈ S, U ≠ ⊤ := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hU'
    · exact hproper_V
    · rcases Finset.mem_image.mp hU' with ⟨L, hL, rfl⟩
      exact hproper_L L (Finset.mem_filter.mp hL).2
  obtain ⟨⟨w, hwV'⟩, hw_avoid⟩ := exists_not_mem_finset_submodules S hS_proper
  -- Decompose `w = c • γ + v` with `c ≠ 0` and set `β := c⁻¹ • w`.
  have hw_not_V : w ∉ V := fun h => hw_avoid _ (Finset.mem_insert_self _ _) h
  obtain ⟨x₁, hx₁, v, hv, hsum⟩ := Submodule.mem_sup.mp hwV'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
  have hc_ne0 : c ≠ 0 := by
    intro hc0
    subst hc0
    rw [zero_smul, zero_add] at hsum
    exact hw_not_V (hsum ▸ hv)
  let β : K := c⁻¹ • w
  have htrH_β : trH β = 1 := by
    have hβ_eq : β = γ + c⁻¹ • v := by
      simp only [β, ← hsum, smul_add, smul_smul, inv_mul_cancel₀ hc_ne0, one_smul]
    rw [hβ_eq]
    have hv_smul : c⁻¹ • v ∈ V := by
      have h1 : c⁻¹ • v = (⟨algebraMap F K c⁻¹, M.algebraMap_mem c⁻¹⟩ : M) • v := by
        simp [Algebra.smul_def]
      rw [h1]
      exact V.smul_mem _ hv
    rw [map_add, htrH_γ]
    have h0 : trH (c⁻¹ • v) = 0 := hv_smul
    rw [h0, add_zero]
  have hβ_prim : Algebra.adjoin F ({β} : Set K) = ⊤ := by
    refine (adjoin_eq_top_iff_intermediateField β).mpr ?_
    by_contra hne
    have hmemS : (IntermediateField.adjoin F ({β} : Set K)).toSubmodule.comap V'.subtype ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨IntermediateField.adjoin F ({β} : Set K),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
    apply hw_avoid _ hmemS
    change w ∈ IntermediateField.adjoin F ({β} : Set K)
    have hw_eq : w = algebraMap F K c * β := by
      simp only [β, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_ne0, map_one, one_mul]
    rw [hw_eq]
    exact (IntermediateField.adjoin F ({β} : Set K)).mul_mem
      (IntermediateField.algebraMap_mem _ c) (IntermediateField.subset_adjoin F {β} rfl)
  -- Consider `Q(X) = ∏ h : H, (X + C (h β)) ∈ K[X]`.
  let Q : K[X] := ∏ h : H, (X + C ((h : K ≃ₐ[F] K) β))
  have hQ_not_F : ∃ k : ℕ, Q.coeff k ∉ (algebraMap F K).range := by
    by_contra hall
    push Not at hall
    let P : F[X] := ∑ k ∈ Q.support, Polynomial.monomial k (Classical.choose (hall k))
    have hP_map : P.map (algebraMap F K) = Q := by
      ext k
      rw [Polynomial.coeff_map]
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
        Polynomial.mem_support_iff]
      split_ifs with hk
      · exact Classical.choose_spec (hall k)
      · push Not at hk; rw [map_zero, hk]
    have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun h _ => Polynomial.monic_X_add_C _
    have hQ_deg : Q.natDegree = p := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun h _ => Polynomial.monic_X_add_C _]
      simp [hcardH]
    have hP_ne0 : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.map_zero] at hP_map; exact hQ_monic.ne_zero hP_map.symm
    have hP_deg : P.natDegree = p := by
      rw [← hQ_deg, ← hP_map]
      exact (Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective P).symm
    have hP_root : Polynomial.aeval (-β) P = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP_map, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : H)) ?_
      simp
    have hmin_le : (minpoly F (-β)).natDegree ≤ p := by
      rw [← hP_deg]
      exact Polynomial.natDegree_le_of_dvd (minpoly.dvd F (-β) hP_root) hP_ne0
    have hneg_prim : Algebra.adjoin F ({-β} : Set K) = ⊤ := by
      rw [eq_top_iff, ← hβ_prim, Algebra.adjoin_le_iff]
      rintro _ rfl
      have h1 : -β ∈ Algebra.adjoin F ({-β} : Set K) := Algebra.subset_adjoin rfl
      simpa using neg_mem h1
    have hmin_eq_n : (minpoly F (-β)).natDegree = n := by
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) (-β))
      have h2 : IntermediateField.adjoin F ({-β} : Set K) = ⊤ :=
        (adjoin_eq_top_iff_intermediateField (-β)).mp hneg_prim
      rw [h2] at h1
      simpa [n] using h1.symm
    omega
  obtain ⟨k, hk⟩ := hQ_not_F
  -- Since `Q.coeff k ∉ F` and `IsGalois F K`, some `τ : K ≃ₐ[F] K` moves `Q.coeff k`.
  have hτ_ex : ∃ τ : K ≃ₐ[F] K, τ (Q.coeff k) ≠ Q.coeff k := by
    by_contra hall
    push Not at hall
    have hff : Q.coeff k ∈ IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K)) :=
      fun ⟨τ, _⟩ => hall τ
    rw [IsGalois.fixedField_top] at hff
    exact hk (IntermediateField.mem_bot.mp hff)
  obtain ⟨τ, hτ⟩ := hτ_ex
  let R : K[X] := Q.map (τ : K →+* K) - Q
  have hR_ne0 : R ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : K[X] => q.coeff k) h0
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hτ (sub_eq_zero.mp hc)
  have hbad_t : {t : F | R.eval (algebraMap F K t) = 0}.Finite := by
    change ((algebraMap F K) ⁻¹' {x : K | R.eval x = 0}).Finite
    refine Set.Finite.preimage (algebraMap F K).injective.injOn ?_
    exact (R.roots.toFinset.finite_toSet).subset fun x hx => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne0, Polynomial.IsRoot.def]
      exact hx
  obtain ⟨t, _, ht⟩ := (Set.infinite_univ.sdiff hbad_t).nonempty
  -- Set `α := β + algebraMap F K t`: primitive, `Tr_H α ∈ F` (deg 1), `Nm_H α ∉ F` (deg ≥ 2)!
  let α : K := β + algebraMap F K t
  have hα_prim : Algebra.adjoin F ({α} : Set K) = ⊤ := by
    rw [eq_top_iff, ← hβ_prim, Algebra.adjoin_le_iff]
    rintro _ rfl
    have h1 : α ∈ Algebra.adjoin F ({α} : Set K) := Algebra.subset_adjoin rfl
    have h2 := sub_mem h1 (Subalgebra.algebraMap_mem (Algebra.adjoin F ({α} : Set K)) t)
    simpa [α] using h2
  have hTr_mem : (∑ h : H, (h : K ≃ₐ[F] K) α) ∈ (algebraMap F K).range := by
    have h1 : (∑ h : H, (h : K ≃ₐ[F] K) α) = trH β + ∑ _ : H, algebraMap F K t := by
      simp [α, trH, Finset.sum_add_distrib]
    rw [h1, htrH_β]
    refine ⟨1 + p * t, ?_⟩
    simp [hcardH]
  have hNm_eval : (∏ h : H, (h : K ≃ₐ[F] K) α) = Q.eval (algebraMap F K t) := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      α, map_add, AlgEquiv.commutes]
    refine Finset.prod_congr rfl fun h _ => add_comm _ _
  have hNm_not_mem : (∏ h : H, (h : K ≃ₐ[F] K) α) ∉ (algebraMap F K).range := by
    rintro ⟨r, hr⟩
    apply ht
    change R.eval (algebraMap F K t) = 0
    simp only [R, Polynomial.eval_sub]
    have hmap_eval : (Q.map (τ : K →+* K)).eval (algebraMap F K t) = τ (Q.eval (algebraMap F K t)) := by
      have h1 : (Q.map (τ : K →+* K)).eval (τ (algebraMap F K t)) = τ (Q.eval (algebraMap F K t)) := by
        rw [Polynomial.eval_map]
        have h2 := Polynomial.hom_eval₂ Q (RingHom.id K) (τ : K →+* K) (algebraMap F K t)
        rw [RingHom.comp_id] at h2
        exact h2.symm
      rw [AlgEquiv.commutes] at h1
      exact h1
    rw [hmap_eval, ← hNm_eval, ← hr]
    simp
  have heq := hsymm K α hα_prim H
  have hd1 : (minpoly F (∑ h : H, (h : K ≃ₐ[F] K) α)).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr hTr_mem
  have hd2 : (minpoly F (∏ h : H, (h : K ≃ₐ[F] K) α)).natDegree ≠ 1 := fun h =>
    hNm_not_mem (minpoly.natDegree_eq_one_iff.mp h)
  exact hd2 (heq.symm.trans hd1)

/-- Every finite field `F` fails `HasSymmetricTraceNorm F` (via its degree-4 Galois extension). -/
private theorem not_symm_finite {F : Type u} [Field F] [Finite F] :
    ¬ HasSymmetricTraceNorm F := by
  intro hsymm
  let _ : Fintype F := Fintype.ofFinite F
  set q : ℕ := Fintype.card F with hq_def
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  set p : ℕ := ringChar F
  have : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  obtain ⟨r, _, hq_eq⟩ := FiniteField.card F p
  have hq_eq' : q = p ^ (r : ℕ) := hq_def.trans hq_eq
  have hq_cast0 : (q : F) = 0 := by
    rw [hq_eq', Nat.cast_pow, show (p : F) = 0 from CharP.cast_eq_zero F p]
    exact zero_pow (Nat.ne_of_gt (PNat.pos r))
  let f : F[X] := X ^ (q ^ 4) - X
  have hq4_gt1 : 1 < q ^ 4 := by
    have : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq_ge2 4
    omega
  have hf_deg : f.natDegree = q ^ 4 := by
    have h1 : (X ^ (q ^ 4) : F[X]).natDegree = q ^ 4 := Polynomial.natDegree_X_pow (q ^ 4)
    have h2 : (X : F[X]).natDegree = 1 := Polynomial.natDegree_X
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), h1]
  have hf_deriv : f.derivative = -1 := by
    simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hq4_0 : ((q ^ 4 : ℕ) : F) = 0 := by rw [Nat.cast_pow, hq_cast0, zero_pow (by norm_num)]
    rw [hq4_0, map_zero, zero_mul, zero_sub]
  have hf_sep : f.Separable := by
    refine ⟨0, -1, ?_⟩
    rw [hf_deriv]; ring
  let K : Type u := f.SplittingField
  have : IsGalois F K := IsGalois.of_separable_splitting_field hf_sep
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have : Fintype K := Fintype.ofFinite K
  -- Every element of `K` satisfies `x ^ (q ^ 4) = x`.
  have hadd_pow_p : ∀ (n : ℕ) (x y : K), (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
  have hadd_pow_q : ∀ (m : ℕ) (x y : K), (x + y) ^ (q ^ m) = x ^ (q ^ m) + y ^ (q ^ m) := by
    intro m x y
    rw [hq_eq', ← pow_mul]
    exact hadd_pow_p ((r : ℕ) * m) x y
  have hK_pow4 : ∀ x : K, x ^ (q ^ 4) = x := by
    let S : Subalgebra F K :=
      { carrier := {x : K | x ^ (q ^ 4) = x}
        one_mem' := one_pow _
        mul_mem' := fun {x y} hx hy => by
          change (x * y) ^ (q ^ 4) = x * y
          rw [mul_pow, hx, hy]
        zero_mem' := zero_pow (by positivity)
        add_mem' := fun {x y} hx hy => by
          change (x + y) ^ (q ^ 4) = x + y
          rw [hadd_pow_q 4, hx, hy]
        algebraMap_mem' := fun a => by
          change (algebraMap F K a) ^ (q ^ 4) = algebraMap F K a
          rw [← map_pow]
          congr 1
          have ha : a ^ q = a := FiniteField.pow_card a
          calc a ^ (q ^ 4) = (((a ^ q) ^ q) ^ q) ^ q := by
                rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
            _ = a := by rw [ha, ha, ha, ha] }
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet (K := F) (f := f),
        Algebra.adjoin_le_iff]
      intro x hx
      have hroot : Polynomial.aeval x f = 0 := (Polynomial.mem_rootSet.mp hx).2
      simp only [f, map_sub, map_pow, Polynomial.aeval_X] at hroot
      exact sub_eq_zero.mp hroot
    intro x
    have hx : x ∈ S := htop ▸ trivial
    exact hx
  -- Compute `Fintype.card K = q ^ 4` and `Module.finrank F K = 4`.
  have hcardK : Fintype.card K = q ^ 4 := by
    have hfK_ne0 : f.map (algebraMap F K) ≠ 0 := by
      intro h0
      have h1 : f = 0 := Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective
        (by rw [h0, Polynomial.map_zero])
      have h2 := congrArg Polynomial.derivative h1
      rw [hf_deriv, Polynomial.derivative_zero] at h2
      exact neg_ne_zero.mpr one_ne_zero h2
    have hsplits : (f.map (algebraMap F K)).Splits := Polynomial.SplittingField.splits f
    have hcard_roots : (f.map (algebraMap F K)).roots.card = q ^ 4 := by
      rw [Polynomial.splits_iff_card_roots.mp hsplits,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hf_deg]
    have hnodup : (f.map (algebraMap F K)).roots.Nodup :=
      Polynomial.nodup_roots (hf_sep.map)
    have hset_eq : (f.map (algebraMap F K)).roots.toFinset = Finset.univ := by
      ext x
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hfK_ne0, Polynomial.IsRoot.def,
        Finset.mem_univ, iff_true]
      simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hK_pow4 x, sub_self]
    rw [← Finset.card_univ, ← hset_eq, Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have hfinK : Module.finrank F K = 4 := by
    have h1 : Fintype.card K = q ^ (Module.finrank F K) := by
      simpa [q, Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := F) (V := K)
    rw [hcardK] at h1
    exact Nat.pow_right_injective hq_ge2 h1.symm
  -- Define Frobenius-squared automorphism `σ(x) = x ^ (q ^ 2)`.
  let hσ_hom : K →ₐ[F] K :=
    { toFun := fun x => x ^ (q ^ 2)
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y (q ^ 2)
      map_zero' := zero_pow (by positivity)
      map_add' := fun x y => hadd_pow_q 2 x y
      commutes' := fun a => by
        rw [← map_pow]
        congr 1
        have ha : a ^ q = a := FiniteField.pow_card a
        calc a ^ (q ^ 2) = (a ^ q) ^ q := by rw [← pow_mul, sq]
          _ = a := by rw [ha, ha] }
  have hσ_invol : ∀ x : K, hσ_hom (hσ_hom x) = x := by
    intro x
    change (x ^ (q ^ 2)) ^ (q ^ 2) = x
    rw [← pow_mul, show q ^ 2 * q ^ 2 = q ^ 4 by ring]
    exact hK_pow4 x
  let σ : K ≃ₐ[F] K := AlgEquiv.ofAlgHom hσ_hom hσ_hom (AlgHom.ext hσ_invol) (AlgHom.ext hσ_invol)
  have hσ_apply : ∀ x : K, σ x = x ^ (q ^ 2) := fun _ => rfl
  have hσ_mul : σ * σ = 1 := by ext x; exact hσ_invol x
  have hσ_ne1 : σ ≠ 1 := by
    intro h1
    let g : K[X] := X ^ (q ^ 2) - X
    have hq2_gt1 : 1 < q ^ 2 := by nlinarith
    have hg_deg : g.natDegree = q ^ 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]
      exact Polynomial.natDegree_X_pow (q ^ 2)
    have hg_ne0 : g ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hg_deg, Polynomial.natDegree_zero] at this
      omega
    have hle : Fintype.card K ≤ g.roots.card := by
      rw [← Finset.card_univ]
      calc Finset.univ.card ≤ g.roots.toFinset.card := by
            refine Finset.card_le_card fun x _ => ?_
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne0, Polynomial.IsRoot.def]
            simp only [g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
            have hx : σ x = x := by rw [h1]; rfl
            rw [hσ_apply] at hx
            exact sub_eq_zero.mpr hx
        _ ≤ g.roots.card := Multiset.toFinset_card_le _
    have hle2 : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
    rw [hcardK] at hle
    rw [hg_deg] at hle2
    have hlt : q ^ 2 < q ^ 4 := by nlinarith
    omega
  -- Subgroup `H = {1, σ}` of order 2.
  let H : Subgroup (K ≃ₐ[F] K) :=
    { carrier := {1, σ}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hσ_mul]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
        rcases ha with rfl | rfl
        · simp
        · right; exact inv_eq_of_mul_eq_one_right hσ_mul }
  have hmemH : ∀ g : K ≃ₐ[F] K, g ∈ ({1, σ} : Finset _) ↔ g ∈ H := fun g => by simp [H]
  -- Any `α : K` with `σ α ≠ α` generates `K` over `F`!
  have hprim_of_moved : ∀ α : K, σ α ≠ α → Algebra.adjoin F ({α} : Set K) = ⊤ := by
    intro α hmove
    let L : IntermediateField F K := IntermediateField.adjoin F ({α} : Set K)
    have hLtop : L = ⊤ := by
      by_contra hne
      have hdvd : Module.finrank F L ∣ 4 := by
        rw [← hfinK]
        exact ⟨Module.finrank L K, (Module.finrank_mul_finrank F L K).symm⟩
      have hlt : Module.finrank F L < 4 := by
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        refine lt_of_le_of_ne hle fun heq => hne ?_
        have hmul := Module.finrank_mul_finrank F L K
        rw [heq, hfinK] at hmul
        have hLK1 : Module.finrank L K = 1 := by omega
        rw [eq_top_iff]
        intro x _
        have hbot : (⊤ : IntermediateField L K) = ⊥ :=
          intermediateField_eq_bot_of_finrank_eq_one (by simpa using hLK1)
        have hx : x ∈ (⊥ : IntermediateField L K) := hbot ▸ trivial
        obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx
        exact hy ▸ y.2
      have hcases : Module.finrank F L = 1 ∨ Module.finrank F L = 2 := by
        have hpos : 0 < Module.finrank F L := Module.finrank_pos
        set d := Module.finrank F L
        interval_cases d <;> simp_all
      have : Fintype L := Fintype.ofFinite L
      have hcardL : Fintype.card L = q ^ Module.finrank F L := by
        simpa [q, Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := F) (V := L)
      let αL : L := ⟨α, IntermediateField.subset_adjoin F {α} rfl⟩
      have hα_fix : α ^ (q ^ 2) = α := by
        rcases hcases with h1 | h2
        · rw [h1, pow_one] at hcardL
          have hpow : αL ^ q = αL := by rw [← hcardL]; exact FiniteField.pow_card αL
          have hpow' : α ^ q = α := congrArg Subtype.val hpow
          calc α ^ (q ^ 2) = (α ^ q) ^ q := by rw [← pow_mul, sq]
            _ = α := by rw [hpow', hpow']
        · rw [h2] at hcardL
          have hpow : αL ^ (q ^ 2) = αL := by rw [← hcardL]; exact FiniteField.pow_card αL
          exact congrArg Subtype.val hpow
      exact hmove (hσ_apply α ▸ hα_fix)
    exact (adjoin_eq_top_iff_intermediateField α).mpr hLtop
  -- No primitive element of `K / F` can satisfy a degree-2 polynomial over `F`.
  have hdeg4 : ∀ α : K, Algebra.adjoin F ({α} : Set K) = ⊤ → (minpoly F α).natDegree = 4 := by
    intro α hprim
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) α)
    have h2 : IntermediateField.adjoin F ({α} : Set K) = ⊤ :=
      (adjoin_eq_top_iff_intermediateField α).mp hprim
    rw [h2] at h1
    rw [← hfinK]
    simpa using h1.symm
  -- Pick `x₀ : K` with `σ x₀ ≠ x₀` and split on whether `(2 : K) = 0`.
  have hx0_ex : ∃ x₀ : K, σ x₀ ≠ x₀ := by
    by_contra hall
    push Not at hall
    exact hσ_ne1 (AlgEquiv.ext hall)
  obtain ⟨x₀, hx₀⟩ := hx0_ex
  by_cases hchar2 : (2 : K) = 0
  · -- Even characteristic: `T = x₀ + σ x₀ ≠ 0`, `α = T⁻¹ * x₀`, `Tr_H α = 1`, `Nm_H α = α² + α ∉ F`.
    have hT_ne0 : x₀ + σ x₀ ≠ 0 := by
      intro hz
      apply hx₀
      have h2x : x₀ + x₀ = 0 := by
        have := congrArg (· * x₀) hchar2
        simpa [two_mul] using this
      calc σ x₀ = (x₀ + σ x₀) + x₀ := by rw [add_comm x₀ (σ x₀), add_assoc, h2x, add_zero]
        _ = x₀ := by rw [hz, zero_add]
    have hT_fix : σ (x₀ + σ x₀) = x₀ + σ x₀ := by
      rw [map_add, show σ (σ x₀) = x₀ from hσ_invol x₀, add_comm]
    let α : K := (x₀ + σ x₀)⁻¹ * x₀
    have hTr_α : α + σ α = 1 := by
      have hσα : σ α = (x₀ + σ x₀)⁻¹ * σ x₀ := by simp only [α, map_mul, map_inv₀, hT_fix]
      rw [hσα, ← mul_add]
      exact inv_mul_cancel₀ hT_ne0
    have hσα_eq : σ α = α + 1 := by
      have h2α : α + α = 0 := by
        have := congrArg (· * α) hchar2
        simpa [two_mul] using this
      calc σ α = α + (α + σ α) := by rw [← add_assoc, h2α, zero_add]
        _ = α + 1 := by rw [hTr_α]
    have hα_move : σ α ≠ α := by rw [hσα_eq]; simp
    have hα_prim : Algebra.adjoin F ({α} : Set K) = ⊤ := hprim_of_moved α hα_move
    have hsum : (∑ h : H, (h : K ≃ₐ[F] K) α) = 1 := by
      rw [← Finset.sum_subtype ({1, σ} : Finset _) hmemH (fun h : K ≃ₐ[F] K => h α),
        Finset.sum_pair (Ne.symm hσ_ne1)]
      exact hTr_α
    have hprod : (∏ h : H, (h : K ≃ₐ[F] K) α) = α ^ 2 + α := by
      rw [← Finset.prod_subtype ({1, σ} : Finset _) hmemH (fun h : K ≃ₐ[F] K => h α),
        Finset.prod_pair (Ne.symm hσ_ne1)]
      simp only [AlgEquiv.one_apply, hσα_eq]
      ring
    have heq := hsymm K α hα_prim H
    rw [hsum, hprod] at heq
    have hd1 : (minpoly F (1 : K)).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨1, by simp⟩
    obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp (heq.symm.trans hd1)
    let Q : F[X] := X ^ 2 + X - C c
    have hQ_root : Polynomial.aeval α Q = 0 := by
      simp only [Q, map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hc, sub_self]
    have hQ_monic : Q.Monic := by
      have h1 : (X ^ 2 + X : F[X]).Monic := (Polynomial.monic_X_pow 2).add_of_left (by simp)
      exact h1.sub_of_left (by
        have hdegC : (C c : F[X]).degree ≤ 0 := Polynomial.degree_C_le
        have hdeg2 : (X ^ 2 + X : F[X]).degree = 2 := by
          rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp
        rw [hdeg2]
        exact lt_of_le_of_lt hdegC (by decide))
    have hQ_deg : Q.natDegree ≤ 2 := by
      calc Q.natDegree ≤ max (X ^ 2 + X : F[X]).natDegree (C c : F[X]).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ 2 := by
          simp only [Polynomial.natDegree_C, max_le_iff, Nat.zero_le, and_true]
          calc (X ^ 2 + X : F[X]).natDegree ≤ max (X ^ 2 : F[X]).natDegree (X : F[X]).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ 2 := by simp
    have hmin_le : (minpoly F α).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hQ_root) hQ_monic.ne_zero).trans hQ_deg
    have hmin_eq4 : (minpoly F α).natDegree = 4 := hdeg4 α hα_prim
    omega
  · -- Odd characteristic: `α = x₀ - σ x₀ ≠ 0`, `σ α = -α`, `Tr_H α = 0`, `Nm_H α = -α² ∉ F`.
    let α : K := x₀ - σ x₀
    have hα_ne0 : α ≠ 0 := sub_ne_zero.mpr hx₀.symm
    have hσα_eq : σ α = -α := by
      simp only [α, map_sub, show σ (σ x₀) = x₀ from hσ_invol x₀]
      ring
    have hα_move : σ α ≠ α := by
      rw [hσα_eq]
      intro hneg
      have h2α : (2 : K) * α = 0 := by
        rw [two_mul]
        nth_rw 1 [← hneg]
        exact neg_add_cancel α
      exact (mul_eq_zero.mp h2α).elim hchar2 hα_ne0
    have hα_prim : Algebra.adjoin F ({α} : Set K) = ⊤ := hprim_of_moved α hα_move
    have hsum : (∑ h : H, (h : K ≃ₐ[F] K) α) = 0 := by
      rw [← Finset.sum_subtype ({1, σ} : Finset _) hmemH (fun h : K ≃ₐ[F] K => h α),
        Finset.sum_pair (Ne.symm hσ_ne1)]
      simp [hσα_eq]
    have hprod : (∏ h : H, (h : K ≃ₐ[F] K) α) = -(α ^ 2) := by
      rw [← Finset.prod_subtype ({1, σ} : Finset _) hmemH (fun h : K ≃ₐ[F] K => h α),
        Finset.prod_pair (Ne.symm hσ_ne1)]
      simp only [AlgEquiv.one_apply, hσα_eq]
      ring
    have heq := hsymm K α hα_prim H
    rw [hsum, hprod] at heq
    have hd1 : (minpoly F (0 : K)).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨0, by simp⟩
    obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp (heq.symm.trans hd1)
    let Q : F[X] := X ^ 2 + C c
    have hQ_root : Polynomial.aeval α Q = 0 := by
      simp only [Q, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hc, add_neg_cancel]
    have hQ_monic : Q.Monic := (Polynomial.monic_X_pow 2).add_of_left (by
      have hdegC : (C c : F[X]).degree ≤ 0 := Polynomial.degree_C_le
      have hdeg2 : (X ^ 2 : F[X]).degree = 2 := Polynomial.degree_X_pow 2
      rw [hdeg2]
      exact lt_of_le_of_lt hdegC (by decide))
    have hQ_deg : Q.natDegree ≤ 2 := by
      calc Q.natDegree ≤ max (X ^ 2 : F[X]).natDegree (C c : F[X]).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ 2 := by simp
    have hmin_le : (minpoly F α).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hQ_root) hQ_monic.ne_zero).trans hQ_deg
    have hmin_eq4 : (minpoly F α).natDegree = 4 := hdeg4 α hα_prim
    omega

private theorem classification_iff (F : Type u) [Field F] :
    HasSymmetricTraceNorm F ↔
      ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K],
        Module.finrank F K = 1 ∨ Nat.Prime (Module.finrank F K) := by
  constructor
  · intro hsymm K _ _ _ _
    by_contra hnot
    push Not at hnot
    rcases finite_or_infinite F with hfin | hinf
    · exact not_symm_finite hsymm
    · exact not_symm_of_composite_infinite K hnot.1 hnot.2 hsymm
  · exact symm_of_one_or_prime

private theorem hasSymm_complex : HasSymmetricTraceNorm ℂ := by
  rw [classification_iff]
  intro K _ _ _ _
  left
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℂ K
  have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℂ) α)
  rw [hα] at h1
  have hirr : Irreducible (minpoly ℂ α) := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hpos : 0 < (minpoly ℂ α).natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  have hdeg_ne0 : (minpoly ℂ α).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))]
    exact_mod_cast (ne_of_gt hpos)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (minpoly ℂ α) hdeg_ne0
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  have hdeg1 : (minpoly ℂ α).natDegree = 1 := by
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · exfalso
      have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hd
      omega
    · have hq0 : q ≠ 0 := fun h0 => hirr.ne_zero (by rw [hq, h0, mul_zero])
      have hdegq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq0, hdegq, add_zero,
        Polynomial.natDegree_X_sub_C]
  rw [hdeg1] at h1
  simpa using h1

private theorem hasSymm_real : HasSymmetricTraceNorm ℝ := by
  rw [classification_iff]
  intro K _ _ _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℝ K
  have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℝ) α)
  rw [hα] at h1
  have hfin : Module.finrank ℝ K = (minpoly ℝ α).natDegree := by simpa using h1
  rw [hfin]
  have hirr : Irreducible (minpoly ℝ α) := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hpos : 0 < (minpoly ℝ α).natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
  have hdeg_ne0 : ((minpoly ℝ α).map (algebraMap ℝ ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))]
    exact_mod_cast (ne_of_gt hpos)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg_ne0
  have hz_eval : Polynomial.aeval z (minpoly ℝ α) = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  by_cases him : z.im = 0
  · left
    have hzr : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (by simp [him])
    rw [hzr, Polynomial.aeval_algebraMap_apply] at hz_eval
    have hrootR : (minpoly ℝ α).IsRoot z.re := (algebraMap ℝ ℂ).injective (by simpa using hz_eval)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hrootR
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · exfalso
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg
      omega
    · have hq0 : q ≠ 0 := fun h0 => hirr.ne_zero (by rw [hq, h0, mul_zero])
      have hdegq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq0, hdegq, add_zero,
        Polynomial.natDegree_X_sub_C]
  · right
    let q : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)
    have hq_map : q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (starRingEnd ℂ z)) := by
      apply Polynomial.funext
      intro w
      simp only [q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hsum : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [two_mul]
      have hprod : z * starRingEnd ℂ z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, sq]
          ring
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
          ring
      calc w ^ 2 - ((2 * z.re : ℝ) : ℂ) * w + ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ)
          = w ^ 2 - (z + starRingEnd ℂ z) * w + z * starRingEnd ℂ z := by rw [hsum, hprod]
        _ = (w - z) * (w - starRingEnd ℂ z) := by ring
    have hz_conj_root : ((minpoly ℝ α).map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) := by
      rw [Polynomial.IsRoot.def]
      have h1 := congrArg (starRingEnd ℂ) hz
      rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at h1
      have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
        ext r; simp
      rw [hcomp, ← Polynomial.eval_map] at h1
      exact h1
    have hdvdC : q.map (algebraMap ℝ ℂ) ∣ (minpoly ℝ α).map (algebraMap ℝ ℂ) := by
      rw [hq_map]
      have h1 : (X - C z) ∣ (minpoly ℝ α).map (algebraMap ℝ ℂ) := Polynomial.dvd_iff_isRoot.mpr hz
      have h2 : (X - C (starRingEnd ℂ z)) ∣ (minpoly ℝ α).map (algebraMap ℝ ℂ) :=
        Polynomial.dvd_iff_isRoot.mpr hz_conj_root
      have hcop : IsCoprime (X - C z) (X - C (starRingEnd ℂ z)) := by
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        refine IsUnit.mk0 _ ?_
        intro hsub
        have hEq : z = starRingEnd ℂ z := sub_eq_zero.mp hsub
        have him' := congrArg Complex.im hEq
        simp at him'
        exact him (by linarith)
      exact hcop.mul_dvd h1 h2
    have hdvdR : q ∣ minpoly ℝ α := (Polynomial.map_dvd_map' (algebraMap ℝ ℂ)).mp hdvdC
    have hq_deg : q.natDegree = 2 := by
      have h1 : (q.map (algebraMap ℝ ℂ)).natDegree = 2 := by
        rw [hq_map, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
      rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective] at h1
    rcases hdvdR with ⟨u, hu⟩
    rcases hirr.isUnit_or_isUnit hu with hq_unit | hu_unit
    · exfalso
      have := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
      omega
    · have hq_ne0 : q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hq_deg; omega
      have hu_ne0 : u ≠ 0 := fun h0 => hirr.ne_zero (by rw [hu, h0, mul_zero])
      have hdegu : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
      rw [hu, Polynomial.natDegree_mul hq_ne0 hu_ne0, hq_deg, hdegu, add_zero]
      exact Nat.prime_two

private theorem not_hasSymm_rat : ¬ HasSymmetricTraceNorm ℚ := by
  intro hsymm
  obtain ⟨K, _, _, _, _, α, hα_adj, H, _, hlt⟩ := part1_parent
  have heq := hsymm K α hα_adj H
  omega

private theorem part3_classification :
    (∀ (F : Type u) [Field F],
      HasSymmetricTraceNorm F ↔
        ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K],
          Module.finrank F K = 1 ∨ Nat.Prime (Module.finrank F K)) ∧
      HasSymmetricTraceNorm ℂ ∧
      HasSymmetricTraceNorm ℝ ∧
      ¬ HasSymmetricTraceNorm ℚ ∧
      ∀ (F : Type u) [Field F] [Finite F], ¬ HasSymmetricTraceNorm F :=
  ⟨classification_iff, hasSymm_complex, hasSymm_real, not_hasSymm_rat, fun _ _ _ => not_symm_finite⟩

end OMA.S_mo_268090_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_268090_c2.main :=
  ⟨OMA.S_mo_268090_c2.Proof.part1_parent,
   OMA.S_mo_268090_c2.Proof.part2_totally_real,
   OMA.S_mo_268090_c2.Proof.part3_classification⟩
