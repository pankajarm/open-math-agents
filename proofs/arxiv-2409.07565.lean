import OMAStatements.S_arxiv_2409_07565
import Mathlib

namespace OMA.W258b

open Filter Topology OMA.S_arxiv_2409_07565

theorem part1 {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ)
    (htr : ∀ U V, tr (U * V) = tr (V * U)) (g : ℝ) (A B : R) :
    doubleAction tr g A B =
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
      singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  have s2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have s4 : ((Real.sqrt 2)⁻¹) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, s2]; norm_num
  have h2 : tr ((A + B) ^ 2) + tr ((A - B) ^ 2) = 2 * tr (A ^ 2) + 2 * tr (B ^ 2) := by
    rw [← map_add, show (A + B) ^ 2 + (A - B) ^ 2 = A ^ 2 + A ^ 2 + (B ^ 2 + B ^ 2) by noncomm_ring]
    simp only [map_add]; ring
  have c1 : tr (A * B * B * A) = tr (A ^ 2 * B ^ 2) := by
    rw [show A * B * B * A = A * (B * B * A) by noncomm_ring, htr,
      show B * B * A * A = B ^ 2 * A ^ 2 by noncomm_ring, htr]
  have c2 : tr (B * A * A * B) = tr (A ^ 2 * B ^ 2) := by
    rw [show B * A * A * B = B * (A * A * B) by noncomm_ring, htr,
      show A * A * B * B = A ^ 2 * B ^ 2 by noncomm_ring]
  have c3 : tr (B * A * B * A) = tr (A * B * A * B) := by
    rw [show B * A * B * A = B * (A * B * A) by noncomm_ring, htr]
  have c4 : tr (B ^ 2 * A ^ 2) = tr (A ^ 2 * B ^ 2) := htr _ _
  have h4 : tr ((A + B) ^ 4) + tr ((A - B) ^ 4) =
      2 * tr (A ^ 4) + 2 * tr (B ^ 4) + 8 * tr (A ^ 2 * B ^ 2) + 4 * tr (A * B * A * B) := by
    rw [← map_add, show (A + B) ^ 4 + (A - B) ^ 4 =
      (A ^ 4 + B ^ 4 + A ^ 2 * B ^ 2 + A * B * A * B + A * B * B * A + B * A * A * B +
        B * A * B * A + B ^ 2 * A ^ 2) +
      (A ^ 4 + B ^ 4 + A ^ 2 * B ^ 2 + A * B * A * B + A * B * B * A + B * A * A * B +
        B * A * B * A + B ^ 2 * A ^ 2) by noncomm_ring]
    simp only [map_add, c1, c2, c3, c4]; ring
  simp only [doubleAction, singleAction, smul_pow, map_smul, smul_eq_mul, s2, s4, map_add]
  linear_combination (-1 / 4 : ℝ) * h2 - (g / 8) * h4

theorem Fform (h : ℝ) : freeEnergyDerivative (critical + h) =
    -4 * (1 + 3 * Real.sqrt (24 * h)) / (1 + Real.sqrt (24 * h)) ^ 3 := by
  simp only [freeEnergyDerivative, critical]
  congr 4 <;> ring_nf

theorem part2 (g : ℝ) (hg : critical < g) (hg0 : g ≠ 0) :
    freeEnergyDerivative g = (secondMoment g - 1) / (2 * g) := by
  simp only [freeEnergyDerivative, secondMoment, critical] at *
  have hpos : 0 ≤ 1 + 24 * g := by linarith
  set s := Real.sqrt (1 + 24 * g) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + 24 * g := Real.sq_sqrt hpos
  have h1 : (1 + s) ≠ 0 := by positivity
  have hg' : g = (s ^ 2 - 1) / 24 := by linarith
  rw [hg']
  have hs1 : s ≠ 1 := by
    intro h; apply hg0; rw [hg', h]; norm_num
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hs1'' : s ^ 2 - 1 ≠ 0 := by
    rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]
    exact mul_ne_zero hs1' (by positivity)
  field_simp
  ring

theorem cont4 : Tendsto (fun h : ℝ => 96 * Real.sqrt h * (3 + Real.sqrt (24 * h)) /
    (1 + Real.sqrt (24 * h)) ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun h : ℝ => 96 * Real.sqrt h * (3 + Real.sqrt (24 * h)) /
      (1 + Real.sqrt (24 * h)) ^ 3) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun h => by positivity)
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using this

theorem part4 : Tendsto (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 0) := by
  refine cont4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Set.mem_Ioi] at hh
  rw [Fform]
  have ht : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hts : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hs0 : 0 ≤ Real.sqrt (24 * h) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (24 * h) ^ 2 = 24 * h := Real.sq_sqrt (by linarith)
  set s := Real.sqrt (24 * h)
  set t := Real.sqrt h
  have h1 : (1 + s) ≠ 0 := by positivity
  rw [div_eq_div_iff (by positivity) ht.ne']
  field_simp
  linear_combination 96 * (3 + s) * hts - 4 * (3 + s) * hs2


theorem cont5 : Tendsto (fun h : ℝ => -4 * Real.sqrt 24 ^ 3 *
    (8 + 9 * Real.sqrt (24 * h) + 3 * Real.sqrt (24 * h) ^ 2) /
    (1 + Real.sqrt (24 * h)) ^ 3) (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  have hc : Continuous (fun h : ℝ => -4 * Real.sqrt 24 ^ 3 *
      (8 + 9 * Real.sqrt (24 * h) + 3 * Real.sqrt (24 * h) ^ 2) /
      (1 + Real.sqrt (24 * h)) ^ 3) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun h => by positivity)
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  convert this using 2
  have hk : Real.sqrt 24 ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  simp only [mul_zero, Real.sqrt_zero]
  linear_combination (32 * Real.sqrt 24) * hk

theorem part5 : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) + 4 - 288 * h) /
        (h * Real.sqrt h))
      (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  refine cont5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Set.mem_Ioi] at hh
  rw [Fform]
  have ht : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hts : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hs0 : 0 ≤ Real.sqrt (24 * h) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (24 * h) ^ 2 = 24 * h := Real.sq_sqrt (by linarith)
  have hsk : Real.sqrt (24 * h) = Real.sqrt 24 * Real.sqrt h := Real.sqrt_mul (by norm_num) h
  set s := Real.sqrt (24 * h)
  set t := Real.sqrt h
  set k := Real.sqrt 24
  have h1 : (1 + s) ≠ 0 := by positivity
  have e1 : -4 * (1 + 3 * s) / (1 + s) ^ 3 + 4 - 288 * h =
      -4 * s ^ 3 * (8 + 9 * s + 3 * s ^ 2) / (1 + s) ^ 3 := by
    rw [show 288 * h = 12 * s ^ 2 by linarith [hs2]]
    field_simp
    ring
  rw [e1, ← hts, hsk]
  field_simp

theorem part3 (c d : ℝ) (hcd : Tendsto
      (fun h : ℝ => (freeEnergyDerivative (critical + h) - c) / Real.sqrt h)
      (𝓝[>] 0) (𝓝 d)) : c = -4 ∧ d = 0 := by
  have hF : Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h)) (𝓝[>] 0) (𝓝 (-4)) := by
    simp only [Fform]
    have hc : Continuous (fun h : ℝ => -4 * (1 + 3 * Real.sqrt (24 * h)) /
        (1 + Real.sqrt (24 * h)) ^ 3) := by
      refine Continuous.div (by fun_prop) (by fun_prop) (fun h => by positivity)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hsq : Tendsto (fun h : ℝ => Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have h1 : Tendsto (fun h : ℝ => freeEnergyDerivative (critical + h) - c) (𝓝[>] 0) (𝓝 0) := by
    have := hcd.mul hsq
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Set.mem_Ioi] at hh
    have ht : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    field_simp
  have h2 := hF.sub_const c
  have hc : -4 - c = 0 := tendsto_nhds_unique h2 h1
  have hc' : c = -4 := by linarith
  refine ⟨hc', ?_⟩
  subst hc'
  have h3 := part4
  simp only [sub_neg_eq_add] at hcd
  exact tendsto_nhds_unique hcd h3

end OMA.W258b

open OMA.W258b in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main :=
  ⟨fun tr htr g A B => part1 tr htr g A B, part2, part3, part4, part5⟩
