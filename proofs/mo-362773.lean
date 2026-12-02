import OMAStatements.S_mo_362773
import Mathlib

namespace W213b
open Polynomial

lemma prod_int (m : ℕ) (hm : 0 < m) (G : ℤ[X]) :
    ∃ k : ℤ, ∏ z ∈ primitiveRoots m ℂ, aeval z G = (k : ℂ) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  have inst : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)) m :=
    IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  generalize IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ) = ζ at hζ
  have hirr := Polynomial.cyclotomic.irreducible_rat hm
  have hint : IsIntegral ℤ (aeval ζ G) := by
    have h1 : IsIntegral ℤ ζ := hζ.isIntegral hm
    have h2 : aeval ζ G ∈ Algebra.adjoin ℤ {ζ} := aeval_mem_adjoin_singleton _ _
    have h3 : Algebra.adjoin ℤ {ζ} ≤ integralClosure ℤ (CyclotomicField m ℚ) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr h1)
    exact h3 h2
  have hn : IsIntegral ℤ (Algebra.norm ℚ (aeval ζ G)) := Algebra.isIntegral_norm ℚ hint
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn
  refine ⟨k, ?_⟩
  have : FiniteDimensional ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.finiteDimensional {m} ℚ (CyclotomicField m ℚ)
  have e := Algebra.norm_eq_prod_embeddings ℚ ℂ (aeval ζ G)
  rw [← hk] at e
  have e2 : ∏ σ : CyclotomicField m ℚ →ₐ[ℚ] ℂ, σ (aeval ζ G)
      = ∏ μ : primitiveRoots m ℂ, aeval (μ : ℂ) G := by
    refine Fintype.prod_equiv (hζ.embeddingsEquivPrimitiveRoots ℂ hirr) _ _ ?_
    intro σ
    rw [IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe]
    exact (aeval_algHom_apply (σ.restrictScalars ℤ) ζ G).symm
  rw [e2, Finset.prod_coe_sort (primitiveRoots m ℂ) (fun z => aeval z G)] at e
  rw [← e]
  simp

lemma nonvanish (m : ℕ) (hm : 0 < m) (hodd : Odd m) (f : ℚ[X]) (n : ℕ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ m) (h1 : ‖aeval ζ f‖ = 1)
    (hk : ∀ k : ℕ, 0 < k → (aeval ζ f) ^ k ≠ 1) (z : ℂ) (hz : IsPrimitiveRoot z m) :
    (aeval z f) ^ ((2 : ℕ) ^ (n + 1)) - (aeval (z ^ 2) f) ^ ((2 : ℕ) ^ n) ≠ 0 := by
  intro h0
  set F : ℚ[X] := f ^ ((2 : ℕ) ^ (n + 1)) - (f.comp (X ^ 2)) ^ ((2 : ℕ) ^ n) with hF
  have hFz : ∀ w : ℂ, aeval w F =
      (aeval w f) ^ ((2 : ℕ) ^ (n + 1)) - (aeval (w ^ 2) f) ^ ((2 : ℕ) ^ n) := by
    intro w
    simp [hF, aeval_comp]
  have hdvd : cyclotomic m ℚ ∣ F := by
    rw [cyclotomic_eq_minpoly_rat hz hm]
    exact minpoly.dvd ℚ z (by rw [hFz]; exact h0)
  have hall : ∀ w : ℂ, IsPrimitiveRoot w m →
      (aeval w f) ^ ((2 : ℕ) ^ (n + 1)) = (aeval (w ^ 2) f) ^ ((2 : ℕ) ^ n) := by
    intro w hw
    have : aeval w F = 0 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, map_mul, cyclotomic_eq_minpoly_rat hw hm, minpoly.aeval, zero_mul]
    rw [hFz] at this
    exact sub_eq_zero.mp this
  have hcop : Nat.Coprime 2 m := (Nat.coprime_two_left).mpr hodd
  have hstep : ∀ j : ℕ, (aeval ζ f) ^ ((2 : ℕ) ^ ((n + 1) * j))
      = (aeval (ζ ^ ((2 : ℕ) ^ j)) f) ^ ((2 : ℕ) ^ (n * j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hw : IsPrimitiveRoot (ζ ^ ((2 : ℕ) ^ j)) m :=
        hζ.pow_of_coprime _ (Nat.Coprime.pow_left j hcop)
      have h2 := hall _ hw
      have e1 : (ζ ^ ((2 : ℕ) ^ j)) ^ 2 = ζ ^ ((2 : ℕ) ^ (j + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [e1] at h2
      calc (aeval ζ f) ^ ((2 : ℕ) ^ ((n + 1) * (j + 1)))
          = ((aeval ζ f) ^ ((2 : ℕ) ^ ((n + 1) * j))) ^ ((2 : ℕ) ^ (n + 1)) := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ = ((aeval (ζ ^ ((2 : ℕ) ^ j)) f) ^ ((2 : ℕ) ^ (n + 1))) ^ ((2 : ℕ) ^ (n * j)) := by
            rw [ih, ← pow_mul, ← pow_mul, mul_comm]
        _ = (aeval (ζ ^ ((2 : ℕ) ^ (j + 1))) f) ^ ((2 : ℕ) ^ (n * (j + 1))) := by
            rw [h2, ← pow_mul, ← pow_add]; ring_nf
  have hr := hstep (Nat.totient m)
  have hmod : (2 : ℕ) ^ Nat.totient m ≡ 1 [MOD m] := Nat.ModEq.pow_totient hcop
  have hζr : ζ ^ ((2 : ℕ) ^ Nat.totient m) = ζ := by
    have hle : 1 ≤ (2 : ℕ) ^ Nat.totient m := Nat.one_le_two_pow
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    have h4 : (2 : ℕ) ^ Nat.totient m = 1 + m * t := by omega
    rw [h4, pow_add, pow_mul, hζ.pow_eq_one, one_pow, pow_one, mul_one]
  rw [hζr] at hr
  have hne : aeval ζ f ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  have hpos : 0 < Nat.totient m := Nat.totient_pos.mpr hm
  have hlt : (2 : ℕ) ^ (n * Nat.totient m) < (2 : ℕ) ^ ((n + 1) * Nat.totient m) := by
    apply Nat.pow_lt_pow_right (by norm_num)
    nlinarith
  have hsplit : (2 : ℕ) ^ ((n + 1) * Nat.totient m) =
      ((2 : ℕ) ^ ((n + 1) * Nat.totient m) - (2 : ℕ) ^ (n * Nat.totient m))
        + (2 : ℕ) ^ (n * Nat.totient m) := by omega
  rw [hsplit, pow_add] at hr
  have hfin : (aeval ζ f) ^ ((2 : ℕ) ^ ((n + 1) * Nat.totient m) - (2 : ℕ) ^ (n * Nat.totient m))
      = 1 := by
    have hne2 : (aeval ζ f) ^ ((2 : ℕ) ^ (n * Nat.totient m)) ≠ 0 := pow_ne_zero _ hne
    exact mul_right_cancel₀ hne2 (by rw [one_mul]; exact hr)
  exact hk _ (by omega) hfin

end W213b

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_362773.main := by
  intro m hm hodd f hdeg ζ hζ h1 hk
  obtain ⟨d, hdM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero hdM
  generalize IsLocalization.integerNormalization (nonZeroDivisors ℤ) f = g at hb
  have hg : g.map (algebraMap ℤ ℚ) = C (d : ℚ) * f := by
    rw [hb]; simp [zsmul_eq_mul]
  refine ⟨d, g, hd, hg, ?_⟩
  intro n
  have hgz : ∀ z : ℂ, aeval z g = (d : ℂ) * aeval z f := by
    intro z
    have := congrArg (aeval z) hg
    rw [aeval_map_algebraMap] at this
    rw [this]; simp
  set G : ℤ[X] := g ^ ((2 : ℕ) ^ (n + 1)) - C (d ^ ((2 : ℕ) ^ n)) * (g.comp (X ^ 2)) ^ ((2 : ℕ) ^ n)
    with hG
  have hGz : ∀ z : ℂ, aeval z G =
      (d : ℂ) ^ ((2 : ℕ) ^ (n + 1)) * OMA.S_mo_362773.difference f n z := by
    intro z
    simp only [hG, OMA.S_mo_362773.difference, map_sub, map_mul, map_pow, aeval_comp, aeval_X,
      aeval_C, hgz]
    simp only [eq_intCast]
    ring
  obtain ⟨k, hk'⟩ := W213b.prod_int m hm G
  have hD : ∀ z ∈ primitiveRoots m ℂ, 0 < ‖OMA.S_mo_362773.difference f n z‖ := by
    intro z hz
    rw [norm_pos_iff]
    exact W213b.nonvanish m hm hodd f n ζ hζ h1 hk z ((mem_primitiveRoots hm).mp hz)
  have hrp : 0 < OMA.S_mo_362773.rootProduct m f n := Finset.prod_pos hD
  refine ⟨hrp, ?_⟩
  have hdR : 0 < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
  have hnorm : ((|(d : ℝ)|) ^ ((2 : ℕ) ^ (n + 1))) ^ (Nat.totient m)
      * OMA.S_mo_362773.rootProduct m f n = |(k : ℝ)| := by
    have e1 := congrArg norm hk'
    rw [norm_prod] at e1
    simp only [hGz, norm_mul, norm_pow] at e1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Complex.card_primitiveRoots] at e1
    simpa [OMA.S_mo_362773.rootProduct] using e1
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : 0 < ((|(d : ℝ)|) ^ ((2 : ℕ) ^ (n + 1))) ^ (Nat.totient m)
      * OMA.S_mo_362773.rootProduct m f n := by positivity
    rw [hnorm] at this
    simp at this
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  rw [← hnorm] at hk1
  have hlog := Real.log_nonneg hk1
  rw [Real.log_mul (by positivity) hrp.ne', Real.log_pow, Real.log_pow] at hlog
  have hφ : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  set L := Real.log |(d : ℝ)|
  set P := Real.log (OMA.S_mo_362773.rootProduct m f n)
  have h2n : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
    have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact_mod_cast this
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold OMA.S_mo_362773.normalizedLog
  rw [div_le_iff₀ (by positivity)]
  have h6 : P / (Nat.totient m : ℝ) + 2 * (2 : ℝ) ^ n * L
      = ((Nat.totient m : ℝ) * (((2 : ℕ) ^ (n + 1) : ℕ) * L) + P) / (Nat.totient m : ℝ) := by
    field_simp
    push_cast
    ring
  have h7 : 0 ≤ P / (Nat.totient m : ℝ) + 2 * (2 : ℝ) ^ n * L := by
    rw [h6]
    exact div_nonneg hlog hφ.le
  nlinarith [mul_le_mul_of_nonneg_right h2n hl2]
