import OMAStatements.S_mo_350643_c2
import Mathlib

open NormedSpace Filter Topology

namespace W350643

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- The bicommutant of `a`. -/
abbrev B (a : 𝔸) : Subalgebra ℂ 𝔸 := Subalgebra.centralizer ℂ (Set.centralizer {a})

noncomputable instance (a : 𝔸) : NormedCommRing (B a) :=
  { (inferInstance : NormedRing (B a)) with
    mul_comm := fun x y => Subtype.ext
      (Set.centralizer_centralizer_comm_of_comm (S := {a})
        (by rintro x rfl y rfl; rfl) x x.2 y y.2) }

instance (a : 𝔸) : CompleteSpace (B a) :=
  (Set.isClosed_centralizer (Set.centralizer {a})).completeSpace_coe

theorem spec_exp (a : 𝔸) (μ : ℂ) (hμ : μ ∈ spectrum ℂ (exp a)) :
    ∃ l ∈ spectrum ℂ a, μ = Complex.exp l := by
  letI : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  letI : NormedAlgebra ℚ (B a) := NormedAlgebra.restrictScalars ℚ ℂ (B a)
  have ha : a ∈ B a := fun c hc => (hc a rfl).symm
  let b : B a := ⟨a, ha⟩
  have h1 : ((exp b : B a) : 𝔸) = exp a :=
    map_exp (B a).val continuous_subtype_val b
  have h2 : μ ∈ spectrum ℂ (exp b) := by
    apply spectrum.subset_subalgebra (exp b)
    rw [h1]; exact hμ
  obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.1 h2
  refine ⟨φ b, ?_, ?_⟩
  · have h3 : φ b ∈ spectrum ℂ b := WeakDual.CharacterSpace.mem_spectrum_iff_exists.2 ⟨φ, rfl⟩
    intro hn
    apply h3
    -- hn : IsUnit (algebraMap (φ b) - a)
    obtain ⟨u, hu⟩ := hn
    have hmem : (↑u⁻¹ : 𝔸) ∈ B a := by
      intro c hc
      have hca : Commute c a := (hc a rfl).symm
      have : Commute c (u : 𝔸) := by
        rw [hu]; exact (Algebra.commute_algebraMap_right _ c).sub_right hca
      exact (this.units_inv_right).eq
    refine IsUnit.of_mul_eq_one (⟨↑u⁻¹, hmem⟩ : B a) ?_
    apply Subtype.ext
    show (algebraMap ℂ 𝔸 (φ b) - a) * ↑u⁻¹ = 1
    rw [← hu]; simp
  · rw [← hφ, Complex.exp_eq_exp_ℂ]
    exact map_exp φ (map_continuous φ) b

theorem pow_tendsto (a : 𝔸) (L : ℝ) (hL : L < 0)
    (h : ∀ l ∈ spectrum ℂ a, l.re ≤ L) :
    Tendsto (fun n : ℕ => ‖exp a ^ n‖) atTop (𝓝 0) := by
  have hr : spectralRadius ℂ (exp a) ≤ ENNReal.ofReal (Real.exp L) := by
    refine iSup₂_le fun μ hμ => ?_
    obtain ⟨l, hl, rfl⟩ := spec_exp a μ hμ
    have e1 : (‖Complex.exp l‖₊ : ENNReal) = ENNReal.ofReal ‖Complex.exp l‖ :=
      (ofReal_norm_eq_enorm _).symm
    rw [e1, Complex.norm_exp]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (h l hl))
  have hL1 : Real.exp L < 1 := by simpa using Real.exp_lt_exp.2 hL
  set q : ℝ := (1 + Real.exp L) / 2 with hq
  have hq1 : q < 1 := by linarith
  have hq0 : 0 < q := by have := Real.exp_pos L; linarith
  have hlt : spectralRadius ℂ (exp a) < ENNReal.ofReal q :=
    lt_of_le_of_lt hr ((ENNReal.ofReal_lt_ofReal_iff hq0).2 (by linarith))
  have hev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (exp a)).eventually
    (gt_mem_nhds hlt)
  have hev2 : ∀ᶠ n : ℕ in atTop, ‖exp a ^ n‖ ≤ q ^ n := by
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    have h1 : ‖exp a ^ n‖ ^ (1 / n : ℝ) < q := (ENNReal.ofReal_lt_ofReal_iff hq0).1 hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    calc ‖exp a ^ n‖ = (‖exp a ^ n‖ ^ (1 / n : ℝ)) ^ n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
          field_simp; simp
      _ ≤ q ^ n := pow_le_pow_left₀ (by positivity) h1.le n
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hev2
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)

end W350643

theorem OMA.solution : type_of% @OMA.S_mo_350643_c2.main := by
  intro X _ _ _ A hL
  letI : NormedAlgebra ℚ (X →L[ℂ] X) := NormedAlgebra.restrictScalars ℚ ℂ (X →L[ℂ] X)
  have hbdd : BddAbove (Complex.re '' spectrum ℂ A) :=
    ((spectrum.isCompact A).image Complex.continuous_re).bddAbove
  have hpow := W350643.pow_tendsto A _ hL
    (fun l hl => le_csSup hbdd (Set.mem_image_of_mem _ hl))
  -- bound on [0,1]
  have hcont : Continuous (fun s : ℝ => ‖NormedSpace.exp ((s : ℂ) • A)‖) := by
    have : Continuous (fun s : ℝ => (s : ℂ) • A) := by fun_prop
    exact (NormedSpace.exp_continuous.comp this).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hcont.continuousOn
  have hC' : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖NormedSpace.exp ((s : ℂ) • A)‖ ≤ C :=
    fun s hs => hC (Set.mem_image_of_mem _ hs)
  have hlim : Tendsto (fun t : ℝ => ‖NormedSpace.exp A ^ ⌊t⌋₊‖ * C) atTop (𝓝 0) := by
    simpa using (hpow.comp tendsto_nat_floor_atTop).mul_const C
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hs : t - ⌊t⌋₊ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.2 (Nat.floor_le ht), by linarith [Nat.lt_floor_add_one t]⟩
  have hsplit : (t : ℂ) • A = (⌊t⌋₊ : ℕ) • A + ((t - ⌊t⌋₊ : ℝ) : ℂ) • A := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]; congr 1; push_cast; ring
  have hcomm : Commute ((⌊t⌋₊ : ℕ) • A) (((t - ⌊t⌋₊ : ℝ) : ℂ) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_nsmul]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC' _ hs) (norm_nonneg _))
