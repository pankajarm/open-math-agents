import OMAStatements.S_mo_35445
import Mathlib

namespace W245c

open Module

theorem trace_pow_restrict {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Free ℂ V]
    [Module.Finite ℂ V] (g : End ℂ V) (μ : ℂ)
    (hg : IsNilpotent (g - algebraMap ℂ (End ℂ V) μ)) (k : ℕ) :
    LinearMap.trace ℂ V (g ^ k) = μ ^ k * (finrank ℂ V : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ (Commute.pow_left (Commute.refl g) k) hg,
      ih, pow_succ]
    ring

theorem key (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ T : Finset ℂ, ∃ d : ℂ → ℕ,
      (∀ k : ℕ, Matrix.trace (A ^ k) = ∑ μ ∈ T, (d μ : ℂ) * μ ^ k) ∧
      (∀ μ ∈ T, 1 ≤ d μ) ∧
      (∀ μ, μ ∈ T ↔ Module.End.HasEigenvalue (Matrix.toLin' A : Module.End ℂ (Fin n → ℂ)) μ) := by
  classical
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' A with hf
  let N : ℂ → Submodule ℂ (Fin n → ℂ) := fun μ => Module.End.maxGenEigenspace f μ
  have hds : DirectSum.IsInternal N :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (Module.End.independent_maxGenEigenspace f)
      (Module.End.iSup_maxGenEigenspace_eq_top f)
  have hfin : {μ | N μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (Module.End.independent_maxGenEigenspace f)
  refine ⟨hfin.toFinset, fun μ => finrank ℂ (N μ), ?_, ?_, ?_⟩
  · intro k
    have hk : ∀ μ, Set.MapsTo (f ^ k) (N μ) (N μ) := fun μ =>
      Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl f) k) μ
    have h1 : Matrix.trace (A ^ k) = LinearMap.trace ℂ _ (f ^ k) := by
      rw [hf, ← Matrix.toLin'_pow, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),
        LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    rw [h1, LinearMap.trace_eq_sum_trace_restrict' hds hfin hk]
    apply Finset.sum_congr rfl
    intro μ _
    have hm : Set.MapsTo f (N μ) (N μ) :=
      Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ
    have hres : (f ^ k).restrict (hk μ) = (f.restrict hm) ^ k := by
      rw [Module.End.pow_restrict k hm]
    have hnil : IsNilpotent (f.restrict hm - algebraMap ℂ (End ℂ (N μ)) μ) := by
      have := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ
      convert this using 1
      ext x
      simp
      rfl
    rw [hres, trace_pow_restrict _ μ hnil k, mul_comm]
  · intro μ hμ
    rw [Set.Finite.mem_toFinset] at hμ
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    exact hμ (Submodule.finrank_eq_zero.mp h0)
  · intro μ
    rw [Set.Finite.mem_toFinset]
    constructor
    · intro h
      apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := finrank ℂ (Fin n → ℂ))
      rw [Module.End.HasGenEigenvalue, Module.End.HasUnifEigenvalue]
      have := Module.End.maxGenEigenspace_eq_genEigenspace_finrank f μ
      simpa [N, this] using h
    · intro h
      exact fun hb => h (eq_bot_iff.mpr (hb ▸ Module.End.eigenspace_le_maxGenEigenspace))

theorem eigen_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    OMA.S_mo_35445.eigen n A z ↔
      Module.End.HasEigenvalue (Matrix.toLin' A : Module.End ℂ (Fin n → ℂ)) z := by
  unfold OMA.S_mo_35445.eigen
  constructor
  · rintro ⟨v, ⟨i, hi⟩, hv⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, fun h => hi (by simp [h])⟩
    funext j
    rw [Matrix.toLin'_apply]
    exact hv j
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    refine ⟨v, ?_, fun i => congrFun hv.1 i⟩
    by_contra hc
    push Not at hc
    exact hv.2 (funext hc)

theorem pow_eig (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (v : Fin n → ℂ)
    (hv : A.mulVec v = z • v) (k : ℕ) : (A ^ k).mulVec v = z ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
      mul_comm z]

theorem eig_le_frob (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (v : Fin n → ℂ)
    (hv0 : v ≠ 0) (hv : B.mulVec v = c • v) :
    ‖c‖ ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2) := by
  have hV : 0 < ∑ j : Fin n, ‖v j‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
    have : 0 < ‖v i‖ := norm_pos_iff.mpr hi
    positivity
  have hrow : ∀ i, ‖c‖ ^ 2 * ‖v i‖ ^ 2 ≤ (∑ j, ‖B i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := by
    intro i
    have h1 : c * v i = ∑ j, B i j * v j := by
      have := congrFun hv i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [← this]; rfl
    have h2 : ‖c * v i‖ ≤ ∑ j, ‖B i j‖ * ‖v j‖ := by
      rw [h1]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖B i j‖) (fun j => ‖v j‖)
    have h4 : ‖c * v i‖ ^ 2 ≤ (∑ j, ‖B i j‖ * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [norm_mul, mul_pow] at h4
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow i)
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have hc2 : ‖c‖ ^ 2 ≤ ∑ i, ∑ j, ‖B i j‖ ^ 2 := le_of_mul_le_mul_right hsum hV
  exact Real.le_sqrt_of_sq_le hc2

end W245c

theorem OMA.solution : type_of% @OMA.S_mo_35445.main := by
  intro n A hn
  obtain ⟨T, d, htr, hd1, hT⟩ := W245c.key n A
  have hE : ∀ z, OMA.S_mo_35445.eigen n A z ↔ z ∈ T :=
    fun z => (W245c.eigen_iff n A z).trans (hT z).symm
  have htr' : ∀ k, ∑ i : Fin n, (A ^ k) i i = ∑ μ ∈ T, (d μ : ℂ) * μ ^ k := htr
  have hsumN : ∑ μ ∈ T, d μ = n := by
    have h0 := htr 0
    simp only [pow_zero, mul_one, Matrix.trace_one, Fintype.card_fin] at h0
    exact_mod_cast h0.symm
  have hsum : ∑ μ ∈ T, (d μ : ℝ) = n := by exact_mod_cast hsumN
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsumN
    omega
  obtain ⟨z0, hz0T, hz0max⟩ := T.exists_max_image (fun z => ‖z‖) hTne
  set R := ‖z0‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  have hrho : OMA.S_mo_35445.rho n A = R := by
    unfold OMA.S_mo_35445.rho
    apply IsGreatest.csSup_eq
    refine ⟨⟨z0, (hE z0).mpr hz0T, rfl⟩, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    exact hz0max z ((hE z).mp hz)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- trace bound
  have htrb : ∀ k, ‖∑ i : Fin n, (A ^ k) i i‖ ≤ n * R ^ k := by
    intro k
    rw [htr' k]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ μ ∈ T, ‖(d μ : ℂ) * μ ^ k‖ ≤ ∑ μ ∈ T, (d μ : ℝ) * R ^ k := by
          apply Finset.sum_le_sum
          intro μ hμ
          rw [norm_mul, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz0max μ hμ) k)
            (Nat.cast_nonneg _)
      _ = n * R ^ k := by rw [← Finset.sum_mul, hsum]
  -- eigenvector of z0
  obtain ⟨v, hv0, hv⟩ : ∃ v : Fin n → ℂ, v ≠ 0 ∧ A.mulVec v = z0 • v := by
    obtain ⟨v, ⟨i, hi⟩, hv⟩ := (hE z0).mpr hz0T
    exact ⟨v, Function.ne_iff.mpr ⟨i, hi⟩, funext fun i => hv i⟩
  have hfrob : ∀ k, R ^ k ≤ Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖(A ^ k) i j‖ ^ 2) := by
    intro k
    have := W245c.eig_le_frob n (A ^ k) (z0 ^ k) v hv0 (W245c.pow_eig n A z0 v hv k)
    rwa [norm_pow] at this
  have hroot : ∀ x : ℝ, 0 ≤ x → ∀ k : ℕ, 0 < k → (x ^ k) ^ (1 / (k : ℝ)) = x := by
    intro x hx k hk
    rw [one_div, Real.pow_rpow_inv_natCast hx (Nat.pos_iff_ne_zero.mp hk)]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [hrho]
    constructor
    · show (‖∑ i : Fin n, (A ^ k) i i‖ / (n : ℝ)) ^ (1 / (k : ℝ)) ≤ R
      have h1 : ‖∑ i : Fin n, (A ^ k) i i‖ / (n : ℝ) ≤ R ^ k := by
        rw [div_le_iff₀ hnR]; linarith [htrb k]
      calc _ ≤ (R ^ k) ^ (1 / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = R := hroot R hR0 k hk
    · show R ≤ (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖(A ^ k) i j‖ ^ 2)) ^ (1 / (k : ℝ))
      calc R = (R ^ k) ^ (1 / (k : ℝ)) := (hroot R hR0 k hk).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (hfrob k) (by positivity)
  · have hmem : ∀ z, z ∈ spectrum ℂ A ↔ z ∈ T := fun z => by
      rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum, hT]
    have hsp : spectralRadius ℂ A = ENNReal.ofReal R := by
      unfold spectralRadius
      apply le_antisymm
      · apply iSup₂_le
        intro z hz
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
        exact ENNReal.ofReal_le_ofReal (hz0max z ((hmem z).mp hz))
      · apply le_iSup₂_of_le z0 ((hmem z0).mpr hz0T)
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
    let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.frobeniusNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.frobeniusNormedAlgebra
    have _ : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
    have hg := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
    rw [hsp] at hg
    have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hg
    rw [ENNReal.toReal_ofReal hR0] at h2
    have h3 := h2.comp (Filter.tendsto_add_atTop_nat 1)
    rw [hrho]
    refine h3.congr ?_
    intro k
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (by positivity)]
    show ‖A ^ (k + 1)‖ ^ (1 / ((k + 1 : ℕ) : ℝ)) =
      (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ‖(A ^ (k + 1)) i j‖ ^ 2)) ^ (1 / ((k + 1 : ℕ) : ℝ))
    congr 1
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
  · intro eps heps
    rw [hrho]
    by_contra hcon
    push Not at hcon
    have hlow0 : ∀ k, 0 ≤ OMA.S_mo_35445.lower n A k := fun k =>
      Real.rpow_nonneg (by positivity) _
    have hre : 0 ≤ R - eps := le_trans (hlow0 1) (hcon 1 one_pos)
    have hRpos : 0 < R := by linarith
    have hz0 : z0 ≠ 0 := norm_pos_iff.mp hRpos
    have hl : ∀ k : ℕ, ‖∑ i : Fin n, (A ^ (k + 1)) i i‖ ≤ n * (R - eps) ^ (k + 1) := by
      intro k
      have h1 := hcon (k + 1) (Nat.succ_pos k)
      unfold OMA.S_mo_35445.lower at h1
      set x := ‖∑ i : Fin n, (A ^ (k + 1)) i i‖ / (n : ℝ) with hx
      have hx0 : 0 ≤ x := by positivity
      have h2 : x ≤ (R - eps) ^ (k + 1) := by
        have := pow_le_pow_left₀ (Real.rpow_nonneg hx0 _) h1 (k + 1)
        have h3 : (x ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = x := by
          rw [one_div, Real.rpow_inv_natCast_pow hx0 (Nat.succ_ne_zero k)]
        rwa [h3] at this
      rw [hx, div_le_iff₀ hnR] at h2
      linarith
    set q := (R - eps) / R with hq
    have hq0 : 0 ≤ q := div_nonneg hre hR0
    have hq1 : q < 1 := by rw [hq, div_lt_one hRpos]; linarith
    let w : ℂ → ℂ := fun μ => μ / z0
    have hw : ∀ μ ∈ T, ‖w μ‖ ≤ 1 := by
      intro μ hμ
      simp only [w, norm_div]
      exact div_le_one_of_le₀ (hz0max μ hμ) hR0
    have hw1 : ∀ μ ∈ T.erase z0, w μ ≠ 1 := by
      intro μ hμ h
      simp only [w] at h
      exact (Finset.mem_erase.mp hμ).1 ((div_eq_one_iff_eq hz0).mp h)
    let D : ℝ := ∑ μ ∈ T.erase z0, (d μ : ℝ) * (2 / ‖w μ - 1‖)
    let C : ℝ := n / (1 - q)
    obtain ⟨N, hN⟩ := exists_nat_gt (C + D)
    let S : ℂ := ∑ k ∈ Finset.range N, (∑ i : Fin n, (A ^ (k + 1)) i i) / z0 ^ (k + 1)
    have hSup : ‖S‖ ≤ C := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range N, ‖(∑ i : Fin n, (A ^ (k + 1)) i i) / z0 ^ (k + 1)‖
          ≤ ∑ k ∈ Finset.range N, (n : ℝ) * q ^ k := by
            apply Finset.sum_le_sum
            intro k _
            rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
            calc _ ≤ (n : ℝ) * (R - eps) ^ (k + 1) := hl k
              _ = n * q ^ (k + 1) * R ^ (k + 1) := by
                rw [hq, div_pow, mul_assoc, div_mul_cancel₀ _ (by positivity)]
              _ ≤ n * q ^ k * R ^ (k + 1) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ k)
        _ = n * ∑ k ∈ Finset.range N, q ^ k := by rw [Finset.mul_sum]
        _ ≤ n * (q ^ 0 / (1 - q)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [Finset.range_eq_Ico]
            exact geom_sum_Ico_le_of_lt_one hq0 hq1
        _ = C := by simp [C]; ring
    have hSeq : S = ∑ μ ∈ T, (d μ : ℂ) * ∑ k ∈ Finset.range N, (w μ) ^ (k + 1) := by
      simp only [S]
      have : ∀ k ∈ Finset.range N, (∑ i : Fin n, (A ^ (k + 1)) i i) / z0 ^ (k + 1)
          = ∑ μ ∈ T, (d μ : ℂ) * (w μ) ^ (k + 1) := by
        intro k _
        rw [htr' (k + 1), Finset.sum_div]
        apply Finset.sum_congr rfl
        intro μ _
        simp only [w, div_pow]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro μ _
      rw [Finset.mul_sum]
    have hEb : ‖∑ μ ∈ T.erase z0, (d μ : ℂ) * ∑ k ∈ Finset.range N, (w μ) ^ (k + 1)‖ ≤ D := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ hμ => ?_)
      rw [norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hne : w μ - 1 ≠ 0 := sub_ne_zero.mpr (hw1 μ hμ)
      have hwle := hw μ (Finset.mem_of_mem_erase hμ)
      have hgs : ∑ k ∈ Finset.range N, (w μ) ^ (k + 1)
          = w μ * ((w μ ^ N - 1) / (w μ - 1)) := by
        rw [← geom_sum_eq (hw1 μ hμ), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hgs, norm_mul, norm_div (w μ ^ N - 1)]
      have hpos : 0 < ‖w μ - 1‖ := norm_pos_iff.mpr hne
      have hnum : ‖w μ ^ N - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, norm_one]
        have := pow_le_one₀ (norm_nonneg _) hwle (n := N)
        linarith
      calc ‖w μ‖ * (‖w μ ^ N - 1‖ / ‖w μ - 1‖) ≤ 1 * (2 / ‖w μ - 1‖) := by
            apply mul_le_mul hwle _ (by positivity) zero_le_one
            exact div_le_div_of_nonneg_right hnum hpos.le
        _ = 2 / ‖w μ - 1‖ := one_mul _
    have hz0w : w z0 = 1 := div_self hz0
    rw [hSeq, ← Finset.add_sum_erase T _ hz0T, hz0w] at hSup
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hSup
    have hlow : (N : ℝ) - D ≤ ‖(d z0 : ℂ) * (N : ℂ) +
        ∑ μ ∈ T.erase z0, (d μ : ℂ) * ∑ k ∈ Finset.range N, (w μ) ^ (k + 1)‖ := by
      have h1 := norm_sub_norm_le ((d z0 : ℂ) * (N : ℂ))
        (-(∑ μ ∈ T.erase z0, (d μ : ℂ) * ∑ k ∈ Finset.range N, (w μ) ^ (k + 1)))
      rw [sub_neg_eq_add, norm_neg] at h1
      have h2 : (N : ℝ) ≤ ‖(d z0 : ℂ) * (N : ℂ)‖ := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        have : (1 : ℝ) ≤ d z0 := by exact_mod_cast hd1 z0 hz0T
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      linarith
    linarith
