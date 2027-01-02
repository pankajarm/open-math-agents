import OMAStatements.S_mo_169269_c2
import Mathlib

namespace W169269

open OMA.S_mo_169269_c2

lemma toep_nat (m : ℕ) (f : ℕ → ℂ) (i : ℕ) :
    toeplitz (m : ℤ) f i = if m ≤ i then f (i - m) else 0 := by
  show (if 0 ≤ (i : ℤ) - m then f ((i : ℤ) - m).toNat else 0) = _
  by_cases h : m ≤ i
  · rw [if_pos (by omega), if_pos h]
    congr 1
    omega
  · rw [if_neg (by omega), if_neg h]

lemma toep_neg (m : ℕ) (f : ℕ → ℂ) (i : ℕ) :
    toeplitz (-(m : ℤ)) f i = f (i + m) := by
  show (if 0 ≤ (i : ℤ) - -(m : ℤ) then f ((i : ℤ) - -(m : ℤ)).toNat else 0) = _
  rw [if_pos (by omega)]
  congr 1
  omega

/-- Restriction to the first `m` coefficients. -/
def restr (m : ℕ) : (ℕ → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun g j := g j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension by zero. -/
noncomputable def extz (m : ℕ) (v : Fin m → ℂ) : ℕ → ℂ :=
  fun i => if h : i < m then v ⟨i, h⟩ else 0

lemma restr_extz (m : ℕ) (v : Fin m → ℂ) : restr m (extz m v) = v := by
  funext j
  simp [restr, extz, j.isLt]

lemma restr_surj (m : ℕ) : Function.Surjective (restr m) :=
  fun v => ⟨extz m v, restr_extz m v⟩

lemma ker_nat (m : ℕ) : LinearMap.ker (toeplitz (m : ℤ)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro f hf
  funext j
  have := congrFun hf (j + m)
  rw [toep_nat, if_pos (by omega)] at this
  simpa using this

lemma range_nat (m : ℕ) : LinearMap.range (toeplitz (m : ℤ)) = LinearMap.ker (restr m) := by
  ext g
  constructor
  · rintro ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    funext j
    show toeplitz (m : ℤ) f j = 0
    rw [toep_nat, if_neg (by omega)]
  · intro hg
    rw [LinearMap.mem_ker] at hg
    refine ⟨fun i => g (i + m), ?_⟩
    funext i
    rw [toep_nat]
    split_ifs with h
    · congr 1
      omega
    · have := congrFun hg ⟨i, by omega⟩
      simpa [restr] using this.symm

lemma range_neg (m : ℕ) : LinearMap.range (toeplitz (-(m : ℤ))) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro g
  refine ⟨fun j => if m ≤ j then g (j - m) else 0, ?_⟩
  funext i
  rw [toep_neg, if_pos (by omega)]
  congr 1
  omega

/-- The kernel of `T_{z^{-m}}` is identified with `Fin m → ℂ` by restriction. -/
noncomputable def kerEquiv (m : ℕ) :
    LinearMap.ker (toeplitz (-(m : ℤ))) ≃ₗ[ℂ] (Fin m → ℂ) :=
  LinearEquiv.ofBijective ((restr m).comp (LinearMap.ker (toeplitz (-(m : ℤ)))).subtype) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      have ha := a.2
      have hb := b.2
      rw [LinearMap.mem_ker] at ha hb
      funext i
      by_cases h : i < m
      · have := congrFun hab ⟨i, h⟩
        simpa [restr] using this
      · have h1 := congrFun ha (i - m)
        have h2 := congrFun hb (i - m)
        rw [toep_neg, Nat.sub_add_cancel (by omega)] at h1 h2
        simp only [Pi.zero_apply] at h1 h2
        rw [h1, h2]
    · intro v
      refine ⟨⟨extz m v, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker]
        funext i
        rw [toep_neg]
        simp [extz]
      · exact restr_extz m v)

lemma integral_part (n : ℤ) :
    (∮ z in C(0, 1), (z ^ n)⁻¹ * ((n : ℂ) * z ^ (n - 1))) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
  have hc : Set.EqOn (fun z : ℂ => (z ^ n)⁻¹ * ((n : ℂ) * z ^ (n - 1)))
      (fun z : ℂ => (n : ℂ) * (z - 0)⁻¹) (Metric.sphere (0 : ℂ) 1) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
      exact zero_ne_one hz
    simp only [sub_zero]
    rw [zpow_sub_one₀ hz0]
    field_simp
  rw [circleIntegral.integral_congr zero_le_one hc, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (by simp)]

end W169269

open OMA.S_mo_169269_c2 W169269 in
theorem OMA.solution : type_of% @OMA.S_mo_169269_c2.main := by
  intro n
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [this, Complex.I_ne_zero]
  have hint : -(1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C(0, 1), (z ^ n)⁻¹ * ((n : ℂ) * z ^ (n - 1))) = -(n : ℂ) := by
    rw [integral_part]
    field_simp
  rw [hint]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hq : ((ℕ → ℂ) ⧸ LinearMap.range (toeplitz (m : ℤ))) ≃ₗ[ℂ] (Fin m → ℂ) :=
      (Submodule.quotEquivOfEq _ _ (range_nat m)).trans
        ((restr m).quotKerEquivOfSurjective (restr_surj m))
    have hk : Module.finrank ℂ (LinearMap.ker (toeplitz (m : ℤ))) = 0 := by
      rw [ker_nat, finrank_bot]
    have hq' : Module.finrank ℂ ((ℕ → ℂ) ⧸ LinearMap.range (toeplitz (m : ℤ))) = m := by
      rw [hq.finrank_eq, Module.finrank_fin_fun]
    refine ⟨?_, hq.symm.finiteDimensional, ?_, ?_, ?_⟩
    · rw [ker_nat]
      infer_instance
    · rw [hk]
      omega
    · rw [hq']
      omega
    · rw [hk, hq']
      simp
  · have hsub : Subsingleton ((ℕ → ℂ) ⧸ LinearMap.range (toeplitz (-(m : ℤ)))) := by
      rw [Submodule.Quotient.subsingleton_iff]
      exact range_neg m
    have hk : Module.finrank ℂ (LinearMap.ker (toeplitz (-(m : ℤ)))) = m := by
      rw [(kerEquiv m).finrank_eq, Module.finrank_fin_fun]
    have hq' : Module.finrank ℂ ((ℕ → ℂ) ⧸ LinearMap.range (toeplitz (-(m : ℤ)))) = 0 :=
      Module.finrank_zero_of_subsingleton
    refine ⟨(kerEquiv m).symm.finiteDimensional, inferInstance, ?_, ?_, ?_⟩
    · rw [hk]
      omega
    · rw [hq']
      omega
    · rw [hk, hq']
      simp
