import OMAStatements.S_arxiv_2010_02981
import Mathlib

namespace OMA.W238

open MeasureTheory Set

lemma betaInt (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) = ProbabilityTheory.beta α β := by
  have hB := ProbabilityTheory.beta_pos hα hβ
  have h1 := ProbabilityTheory.lintegral_betaPDF_eq_one hα hβ
  rw [ProbabilityTheory.lintegral_betaPDF] at h1
  have h2 : ∫ x in Ioo (0 : ℝ) 1, (1 / ProbabilityTheory.beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae, h1]
    · simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have := hx.1; have : 0 < 1 - x := by linarith [hx.2]
      positivity
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  simp_rw [mul_assoc] at h2
  rw [integral_const_mul] at h2
  field_simp at h2
  exact h2

lemma radial (d : ℕ) (hd : 0 < d) (γ : ℝ) (hγ : 0 ≤ γ) :
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • OMA.S_arxiv_2010_02981.negativeMoment γ (y ^ 2) =
      ProbabilityTheory.beta ((d : ℝ) / 2) (γ + 1) / 2 := by
  let g : ℝ → ℝ := fun y => (1 / 2) * (y ^ ((d : ℝ) / 2 - 1) * OMA.S_arxiv_2010_02981.negativeMoment γ y)
  have hsub := integral_comp_rpow_Ioi g (p := 2) (by norm_num)
  have e1 : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • OMA.S_arxiv_2010_02981.negativeMoment γ (y ^ 2) =
      ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) => ?_)
    simp only [g, smul_eq_mul]
    have hx2 : x ^ (2 : ℝ) = x ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hx2]
    have h3 : (x ^ 2) ^ ((d : ℝ) / 2 - 1) = x ^ ((d : ℝ) - 2) := by
      rw [← hx2, ← Real.rpow_mul hx.le]; congr 1; ring
    rw [h3]
    have h4 : x ^ (d - 1) = x ^ ((2 : ℝ) - 1) * x ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_add hx, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h4]
    norm_num
    ring
  rw [e1, hsub]
  simp only [g]
  rw [integral_const_mul]
  have e2 : ∫ y in Ioi (0 : ℝ), y ^ ((d : ℝ) / 2 - 1) * OMA.S_arxiv_2010_02981.negativeMoment γ y =
      ∫ y in Ioo (0 : ℝ) 1, y ^ ((d : ℝ) / 2 - 1) * (1 - y) ^ ((γ + 1) - 1) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self]
    · refine setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
      simp only [OMA.S_arxiv_2010_02981.negativeMoment, if_pos hy.2]
      ring_nf
    · intro y hy
      have : ¬ y < 1 := fun h => hy.2 ⟨hy.1, h⟩
      simp [OMA.S_arxiv_2010_02981.negativeMoment, this]
  rw [e2, betaInt _ _ (by positivity) (by linarith)]
  ring

theorem aux : ∀ (d : ℕ) (γ : ℝ), 0 < d → 0 ≤ γ →
    (d = 1 → 1 / 2 ≤ γ) → (d = 2 → 0 < γ) →
    ((2 * Real.pi) ^ d)⁻¹ *
        (∫ p : EuclideanSpace ℝ (Fin d), OMA.S_arxiv_2010_02981.negativeMoment γ (‖p‖ ^ 2)) =
      Real.Gamma (γ + 1) /
        (2 ^ d * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (γ + (d : ℝ) / 2 + 1)) := by
  intro d γ hd hγ _ _
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [integral_fun_norm_addHaar volume (fun y => OMA.S_arxiv_2010_02981.negativeMoment γ (y ^ 2)),
    finrank_euclideanSpace_fin, radial d hd γ hγ, Measure.real, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, nsmul_eq_mul, smul_eq_mul]
  have hG1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG3 : 0 < Real.Gamma (γ + (d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hGd : Real.Gamma ((d : ℝ) / 2 + 1) = (d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  rw [ENNReal.toReal_ofReal (by positivity), hGd]
  unfold ProbabilityTheory.beta
  rw [show (d : ℝ) / 2 + (γ + 1) = γ + (d : ℝ) / 2 + 1 by ring]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le]; congr 1; ring
  have hs2 : Real.pi ^ d = (Real.pi ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le]; congr 1; push_cast; ring
  rw [hs, mul_pow, hs2]
  have hA : 0 < Real.pi ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hpi _
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp

end OMA.W238

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := OMA.W238.aux
