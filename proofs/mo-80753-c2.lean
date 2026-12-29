import OMAStatements.S_mo_80753_c2
import Mathlib

namespace OMA.P80753c2

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem p_gt_one : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

/-- Hensel in the p-adic integers: for a prime l other than p, 1 + p z^l is an l-th power. -/
theorem pow_of_int (l : ℕ) (hl : l.Prime) (hlp : l ≠ p) (z : ℤ_[p]) :
    ∃ y : ℤ_[p], y ^ l = 1 + (p : ℤ_[p]) * z ^ l := by
  set c : ℤ_[p] := 1 + (p : ℤ_[p]) * z ^ l with hc
  have e1 : aeval (1 : ℤ_[p]) (X ^ l - C c) = -((p : ℤ_[p]) * z ^ l) := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, one_pow, Algebra.algebraMap_self_apply, hc]
    ring
  have e2 : aeval (1 : ℤ_[p]) (derivative (X ^ l - C c)) = ((l : ℤ) : ℤ_[p]) := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    simp
  have hnd : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro h
    have h' : p ∣ l := by exact_mod_cast h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp.out hl).mp h').symm
  have hlt := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (l : ℤ)).not.mpr hnd
  have hle := PadicInt.norm_le_one ((l : ℤ) : ℤ_[p])
  have hl1 : ‖((l : ℤ) : ℤ_[p])‖ = 1 := le_antisymm hle (not_lt.mp hlt)
  have hnorm : ‖aeval (1 : ℤ_[p]) (X ^ l - C c)‖ <
      ‖aeval (1 : ℤ_[p]) (derivative (X ^ l - C c))‖ ^ 2 := by
    rw [e1, e2, hl1, norm_neg, norm_mul, norm_pow, PadicInt.norm_p]
    have hz := PadicInt.norm_le_one z
    have hzl : ‖z‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have hp1 := p_gt_one (p := p)
    have hpi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hpi : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    nlinarith [pow_nonneg (norm_nonneg z) l]
  obtain ⟨y, hy, -⟩ := hensels_lemma hnorm
  refine ⟨y, ?_⟩
  simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self_apply] at hy
  linear_combination hy

section ext

variable (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem N_mul (x y : K) :
    spectralNorm ℚ_[p] K (x * y) = spectralNorm ℚ_[p] K x * spectralNorm ℚ_[p] K y := by
  have := spectralAlgNorm_mul (K := ℚ_[p]) x y
  simpa only [spectralAlgNorm_def] using this

theorem N_pow (x : K) (n : ℕ) :
    spectralNorm ℚ_[p] K (x ^ n) = spectralNorm ℚ_[p] K x ^ n := by
  induction n with
  | zero => simp [spectralNorm_one]
  | succ n ih => rw [pow_succ, N_mul, ih, pow_succ]

theorem N_add (x y : K) :
    spectralNorm ℚ_[p] K (x + y) ≤ max (spectralNorm ℚ_[p] K x) (spectralNorm ℚ_[p] K y) :=
  isNonarchimedean_spectralNorm x y

theorem N_neg (x : K) : spectralNorm ℚ_[p] K (-x) = spectralNorm ℚ_[p] K x :=
  spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic x)

theorem N_pos {x : K} (hx : x ≠ 0) : 0 < spectralNorm ℚ_[p] K x :=
  spectralNorm_zero_lt hx (Algebra.IsAlgebraic.isAlgebraic x)

theorem N_p : spectralNorm ℚ_[p] K (p : K) = (p : ℝ)⁻¹ := by
  have : (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) := (map_natCast _ p).symm
  rw [this, spectralNorm_extends, Padic.norm_p]

/-- The value group is discrete: a power of the norm, with exponent at most the degree, is an
integer power of p. -/
theorem disc {y : K} (hy : y ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Module.finrank ℚ_[p] K ∧
      ∃ k : ℤ, (m : ℝ) * Real.logb p (spectralNorm ℚ_[p] K y) = k := by
  have hint : IsIntegral ℚ_[p] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  set m := (minpoly ℚ_[p] y).natDegree with hm
  have hm0 : 0 < m := minpoly.natDegree_pos hint
  have hc : (minpoly ℚ_[p] y).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hy
  refine ⟨m, hm0, minpoly.natDegree_le y, -((minpoly ℚ_[p] y).coeff 0).valuation, ?_⟩
  have h1 := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] K y
  rw [Padic.norm_eq_zpow_neg_valuation hc] at h1
  rw [h1, ← hm]
  have hp1 := p_gt_one (p := p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity), ← Real.rpow_intCast,
    Real.logb_rpow hp0 hp1.ne']
  field_simp

theorem N_one_add {w : K} (hw : 1 < spectralNorm ℚ_[p] K w) :
    spectralNorm ℚ_[p] K (1 + w) = spectralNorm ℚ_[p] K w := by
  have h1 : spectralNorm ℚ_[p] K (1 : K) = 1 := spectralNorm_one
  apply le_antisymm
  · have := N_add (p := p) K (1 : K) w
    rw [h1] at this
    exact this.trans (max_le hw.le le_rfl)
  · by_contra hlt
    have hlt' := not_le.mp hlt
    have := N_add (p := p) K (1 + w) (-1 : K)
    rw [N_neg, h1] at this
    have e : (1 + w) + (-1 : K) = w := by ring
    rw [e] at this
    exact absurd this (not_le.mpr (max_lt hlt' hw))

/-- If 1 + p y^l is an l-th power in K for a prime l larger than the degree, then y is in the
unit ball. -/
theorem core (l : ℕ) (hl : l.Prime) (hld : Module.finrank ℚ_[p] K < l) (y z : K)
    (h : 1 + (p : K) * y ^ l = z ^ l) : spectralNorm ℚ_[p] K y ≤ 1 := by
  by_contra hcon
  have hy1 : 1 < spectralNorm ℚ_[p] K y := not_le.mp hcon
  have hp1 := p_gt_one (p := p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [spectralNorm_zero] at hy1
    linarith
  obtain ⟨m1, hm1, hm1d, k1, hk1⟩ := disc (p := p) K hy0
  set a := Real.logb p (spectralNorm ℚ_[p] K y) with ha
  have ha0 : 0 < a := Real.logb_pos hp1 hy1
  have hm1r : (0 : ℝ) < m1 := by exact_mod_cast hm1
  have hk1pos : (0 : ℝ) < k1 := by rw [← hk1]; positivity
  have hk1one : (1 : ℝ) ≤ k1 := by
    have : (0 : ℤ) < k1 := by exact_mod_cast hk1pos
    exact_mod_cast this
  have hlr : (m1 : ℝ) < l := by exact_mod_cast lt_of_le_of_lt hm1d hld
  have hla : 1 < (l : ℝ) * a := by nlinarith
  -- the norm of w = p y^l
  have hNw : spectralNorm ℚ_[p] K ((p : K) * y ^ l) =
      (p : ℝ)⁻¹ * spectralNorm ℚ_[p] K y ^ l := by
    rw [N_mul, N_p, N_pow]
  have hNypos : 0 < spectralNorm ℚ_[p] K y := N_pos (p := p) K hy0
  have hlogw : Real.logb p (spectralNorm ℚ_[p] K ((p : K) * y ^ l)) = -1 + (l : ℝ) * a := by
    rw [hNw, Real.logb_mul (by positivity) (by positivity), Real.logb_inv,
      Real.logb_self_eq_one hp1, Real.logb_pow]
  have hw1 : 1 < spectralNorm ℚ_[p] K ((p : K) * y ^ l) := by
    have hpos : 0 < spectralNorm ℚ_[p] K ((p : K) * y ^ l) := by rw [hNw]; positivity
    have : 0 < Real.logb p (spectralNorm ℚ_[p] K ((p : K) * y ^ l)) := by rw [hlogw]; linarith
    exact (Real.logb_pos_iff hp1 hpos).mp this
  have hz : spectralNorm ℚ_[p] K z ^ l = spectralNorm ℚ_[p] K ((p : K) * y ^ l) := by
    rw [← N_pow, ← h, N_one_add (p := p) K hw1]
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [spectralNorm_zero, zero_pow hl.ne_zero] at hz
    linarith
  obtain ⟨m2, hm2, hm2d, k2, hk2⟩ := disc (p := p) K hz0
  set b := Real.logb p (spectralNorm ℚ_[p] K z) with hb
  have hlb : (l : ℝ) * b = -1 + (l : ℝ) * a := by
    rw [← hlogw, ← hz, Real.logb_pow]
  have key : ((l : ℤ) * m1 * k2 : ℝ) = -((m1 : ℝ) * m2) + (l : ℝ) * m2 * k1 := by
    rw [← hk1, ← hk2]
    push_cast
    linear_combination (m1 : ℝ) * m2 * hlb
  have keyZ : (l : ℤ) * m1 * k2 = -((m1 : ℤ) * m2) + (l : ℤ) * m2 * k1 := by
    exact_mod_cast key
  have hdvd : (l : ℤ) ∣ (m1 : ℤ) * m2 := by
    refine ⟨m2 * k1 - m1 * k2, ?_⟩
    linear_combination keyZ
  have hdvd' : l ∣ m1 * m2 := by exact_mod_cast hdvd
  rcases (Nat.Prime.dvd_mul hl).mp hdvd' with h1 | h2
  · have := Nat.le_of_dvd hm1 h1
    omega
  · have := Nat.le_of_dvd hm2 h2
    omega

theorem hom_ball (τ : ℚ_[p] →+* K) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    spectralNorm ℚ_[p] K (τ x) ≤ 1 := by
  obtain ⟨l, hlge, hl⟩ := Nat.exists_infinite_primes (max (Module.finrank ℚ_[p] K) p + 1)
  have hld : Module.finrank ℚ_[p] K < l := by
    have := le_max_left (Module.finrank ℚ_[p] K) p
    omega
  have hlp : l ≠ p := by
    have := le_max_right (Module.finrank ℚ_[p] K) p
    omega
  obtain ⟨w, hw⟩ := pow_of_int l hl hlp (⟨x, hx⟩ : ℤ_[p])
  have h2 : ((w : ℚ_[p])) ^ l = 1 + (p : ℚ_[p]) * x ^ l := by
    have h := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hw
    push_cast at h
    exact h
  have h3 := congrArg τ h2
  simp only [map_add, map_mul, map_pow, map_one, map_natCast] at h3
  exact core (p := p) K l hl hld (τ x) (τ (w : ℚ_[p])) h3.symm

theorem hom_le (τ : ℚ_[p] →+* K) (x : ℚ_[p]) : spectralNorm ℚ_[p] K (τ x) ≤ ‖x‖ := by
  by_cases hx : x = 0
  · subst hx
    simp [spectralNorm_zero]
  have hp1 := p_gt_one (p := p)
  have hp0 : (0 : ℝ) < p := by linarith
  set v := x.valuation with hv
  have hnx : ‖x‖ = (p : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hx
  have hu : ‖x * (p : ℚ_[p]) ^ (-v)‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_zpow, hnx, neg_neg, ← zpow_add₀ hp0.ne']
    simp
  have h1 := hom_ball (p := p) K τ _ hu
  have e : τ (x * (p : ℚ_[p]) ^ (-v)) = τ x * algebraMap ℚ_[p] K ((p : ℚ_[p]) ^ (-v)) := by
    rw [map_mul, map_zpow₀, map_zpow₀, map_natCast, map_natCast]
  rw [e, N_mul, spectralNorm_extends, Padic.norm_p_zpow, neg_neg] at h1
  rw [hnx, zpow_neg]
  have hpv : (0 : ℝ) < (p : ℝ) ^ v := by positivity
  calc spectralNorm ℚ_[p] K (τ x)
      = (spectralNorm ℚ_[p] K (τ x) * (p : ℝ) ^ v) * ((p : ℝ) ^ v)⁻¹ := by field_simp
    _ ≤ 1 * ((p : ℝ) ^ v)⁻¹ := by gcongr
    _ = ((p : ℝ) ^ v)⁻¹ := one_mul _

theorem hom_eq (τ : ℚ_[p] →+* K) (x : ℚ_[p]) : τ x = algebraMap ℚ_[p] K x := by
  by_contra hne
  have hne' : τ x - algebraMap ℚ_[p] K x ≠ 0 := sub_ne_zero.mpr hne
  have hδ := N_pos (p := p) K hne'
  obtain ⟨r, hr⟩ := Padic.rat_dense p x hδ
  have e : τ x - algebraMap ℚ_[p] K x = τ (x - r) + -(algebraMap ℚ_[p] K (x - r)) := by
    rw [map_sub, map_sub, map_ratCast, map_ratCast]
    ring
  have h1 := N_add (p := p) K (τ (x - r)) (-(algebraMap ℚ_[p] K (x - r)))
  rw [← e, N_neg, spectralNorm_extends] at h1
  have h2 := hom_le K τ (x - r)
  have := h1.trans (max_le h2 le_rfl)
  linarith

theorem aut_fix (σ : K ≃+* K) (x : ℚ_[p]) :
    σ (algebraMap ℚ_[p] K x) = algebraMap ℚ_[p] K x :=
  hom_eq K ((σ : K →+* K).comp (algebraMap ℚ_[p] K)) x

noncomputable def toAlg (σ : K ≃+* K) : K ≃ₐ[ℚ_[p]] K :=
  AlgEquiv.ofRingEquiv (f := σ) (aut_fix K σ)

theorem toAlg_inj : Function.Injective (toAlg (p := p) K) := by
  intro σ τ h
  ext x
  have := congrArg (fun f : K ≃ₐ[ℚ_[p]] K => f x) h
  simpa [toAlg] using this

end ext

end OMA.P80753c2

theorem OMA.solution : type_of% @OMA.S_mo_80753_c2.main := by
  intro p _ K _ _ _
  have hinj := OMA.P80753c2.toAlg_inj (p := p) K
  have : Finite (K ≃+* K) := Finite.of_injective _ hinj
  refine ⟨OMA.P80753c2.hom_eq K, OMA.P80753c2.aut_fix K, inferInstance, ?_⟩
  calc Nat.card (K ≃+* K) ≤ Nat.card (K ≃ₐ[ℚ_[p]] K) := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card (K ≃ₐ[ℚ_[p]] K) := Nat.card_eq_fintype_card
    _ ≤ Module.finrank ℚ_[p] K := AlgEquiv.card_le
