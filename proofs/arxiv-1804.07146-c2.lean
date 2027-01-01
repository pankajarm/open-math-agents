import OMAStatements.S_arxiv_1804_07146_c2
import Mathlib

namespace SU2Gap
open OMA.S_arxiv_1804_07146_c2 MeasureTheory Matrix Filter Topology

lemma coe_inv (x : SU2) : ((x⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = star (x : Matrix (Fin 2) (Fin 2) ℂ) := rfl

instance : ContinuousInv SU2 :=
  ⟨Continuous.subtype_mk (by exact continuous_star.comp continuous_subtype_val) _⟩

instance : IsTopologicalGroup SU2 where

instance : CompactSpace SU2 := by
  have hc : IsClosed ((specialUnitaryGroup (Fin 2) ℂ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have : ((specialUnitaryGroup (Fin 2) ℂ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A; simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    rw [this]
    exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  have hs : ((specialUnitaryGroup (Fin 2) ℂ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) : Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1 := by
    intro A hA i _ j _
    simpa using entry_norm_bound_of_unitary (specialUnitaryGroup_le_unitaryGroup hA) i j
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  exact isCompact_iff_compactSpace.1 (hK.of_isClosed_subset hc hs)

/-- Commuting elements of `SU(2)` have a common eigenvector. -/
lemma common {k : ℕ} (g : Fin k → SU2) (h : ∀ i j, g i * g j = g j * g i) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ i, ∃ l : ℂ, (g i).1 *ᵥ v = l • v := by
  by_cases hs : ∀ i, ∃ l : ℂ, (g i).1 = l • 1
  · refine ⟨![1, 0], by simp, fun i => ?_⟩
    obtain ⟨l, hl⟩ := hs i
    exact ⟨l, by rw [hl]; simp⟩
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (g i).1)
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hv1 : (g i).1 *ᵥ v = a • v := by simpa using hv.apply_eq_smul
  refine ⟨v, hv.2, fun j => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (g j).1 *ᵥ v := ⟨_, rfl⟩
  have hw1 : (g i).1 *ᵥ w = a • w := by
    have hc : (g i).1 * (g j).1 = (g j).1 * (g i).1 := congrArg Subtype.val (h i j)
    rw [hw, mulVec_mulVec, hc, ← mulVec_mulVec, hv1, mulVec_smul]
  rw [← hw]
  by_cases hD : v 0 * w 1 - v 1 * w 0 = 0
  · have hv0 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc; push Not at hc
      exact hv.2 (by ext l; fin_cases l <;> simp [hc.1, hc.2])
    rcases hv0 with h0 | h0
    · refine ⟨w 0 / v 0, ?_⟩
      ext l; fin_cases l
      · simp; field_simp
      · simp; field_simp; linear_combination hD
    · refine ⟨w 1 / v 1, ?_⟩
      ext l; fin_cases l
      · simp; field_simp; linear_combination -hD
      · simp; field_simp
  · exfalso
    refine hi a ?_
    have e1 := congrFun hv1 0
    have e2 := congrFun hv1 1
    have e3 := congrFun hw1 0
    have e4 := congrFun hw1 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4
    have c : ∀ z : ℂ, (v 0 * w 1 - v 1 * w 0) * z = 0 → z = 0 := fun z hz => (mul_eq_zero.1 hz).resolve_left hD
    ext p q
    fin_cases p <;> fin_cases q <;> simp
    · exact sub_eq_zero.1 (c _ (by linear_combination w 1 * e1 - v 1 * e3))
    · exact c _ (by linear_combination v 0 * e3 - w 0 * e1)
    · exact c _ (by linear_combination w 1 * e2 - v 1 * e4)
    · exact sub_eq_zero.1 (c _ (by linear_combination v 0 * e4 - w 0 * e2))

/-- The test function. -/
def F (v : Fin 2 → ℂ) (N : ℕ) (x : SU2) : ℂ := (x.1 *ᵥ v) 0 ^ N

lemma F_cont (v : Fin 2 → ℂ) (N : ℕ) : Continuous (F v N) := by
  unfold F
  have : Continuous fun x : SU2 => x.1 *ᵥ v := continuous_subtype_val.matrix_mulVec continuous_const
  exact ((continuous_apply 0).comp this).pow N

lemma F_mul {v : Fin 2 → ℂ} {l : ℂ} {g : SU2} (h : g.1 *ᵥ v = l • v) (N : ℕ) (x : SU2) :
    F v N (x * g) = l ^ N * F v N x := by
  unfold F
  rw [show (x * g).1 = x.1 * g.1 from rfl, ← mulVec_mulVec, h, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow]

lemma pow_vec {v : Fin 2 → ℂ} {l : ℂ} {g : SU2} (h : g.1 *ᵥ v = l • v) (N : ℕ) : (g ^ N).1 *ᵥ v = l ^ N • v := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', show (g * g ^ N).1 = g.1 * (g ^ N).1 from rfl, ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul,
      pow_succ]

lemma inv_vec {v : Fin 2 → ℂ} (hv : v ≠ 0) {l : ℂ} {g : SU2} (h : g.1 *ᵥ v = l • v) : (g⁻¹).1 *ᵥ v = l⁻¹ • v := by
  have h1 : (g⁻¹).1 *ᵥ (g.1 *ᵥ v) = v := by
    rw [mulVec_mulVec, show (g⁻¹).1 * g.1 = (g⁻¹ * g).1 from rfl, inv_mul_cancel]; simp
  rw [h, mulVec_smul] at h1
  have hl : l ≠ 0 := by rintro rfl; exact hv (by rw [← h1, zero_smul])
  calc _ = l⁻¹ • (l • (g⁻¹).1 *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
    _ = _ := by rw [h1]

/-- A diagonal element which multiplies the first row by `z`. -/
noncomputable def d (t : ℝ) : SU2 :=
  ⟨!![Complex.exp (t * Complex.I), 0; 0, Complex.exp (-(t * Complex.I))], by
    have e : (starRingEnd ℂ) (Complex.exp (t * Complex.I)) = Complex.exp (-(t * Complex.I)) := by
      rw [← Complex.exp_conj]; simp
    have e' : (starRingEnd ℂ) (Complex.exp (-(t * Complex.I))) = Complex.exp (t * Complex.I) := by
      rw [← Complex.exp_conj]; simp
    have e1 : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by rw [← Complex.exp_add]; simp
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e, e', e1, mul_comm _ (Complex.exp (t * Complex.I))]
    · rw [det_fin_two_of]; simpa using e1⟩

lemma F_d (v : Fin 2 → ℂ) {N : ℕ} (hN : 0 < N) (x : SU2) : F v N (d (Real.pi / N) * x) = -F v N x := by
  unfold F
  have h1 : ((d (Real.pi / N) * x).1 *ᵥ v) 0 = Complex.exp ((Real.pi / N : ℝ) * Complex.I) * (x.1 *ᵥ v) 0 := by
    rw [show (d (Real.pi / N) * x).1 = (d (Real.pi / N)).1 * x.1 from rfl, ← mulVec_mulVec]
    simp [d, mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : Complex.exp ((Real.pi / N : ℝ) * Complex.I) ^ N = -1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast; field_simp
  rw [h1, mul_pow, h2]; ring

lemma F_ne {v : Fin 2 → ℂ} (hv : v ≠ 0) (N : ℕ) : ∃ x, F v N x ≠ 0 := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext l; fin_cases l <;> simp [h0, h1])
    refine ⟨⟨!![0, 1; -1, 0], ?_⟩, ?_⟩
    · rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [det_fin_two_of]
    · unfold F; refine pow_ne_zero _ ?_
      simpa [mulVec, dotProduct, Fin.sum_univ_two] using h1
  · exact ⟨1, by unfold F; refine pow_ne_zero _ ?_; simpa using h0⟩

end SU2Gap

open SU2Gap OMA.S_arxiv_1804_07146_c2 MeasureTheory Matrix Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146_c2.main := by
  intro _ _ μ _ _ k g hk ⟨c, hc, hgap⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv, hl⟩ := common g hcon
  choose l hl using hl
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.1 hv
  -- the eigenvalue of the test function, as a function of the powers
  let Φ : (Fin k → SU2) → ℝ := fun h =>
    (1 / (2 * k) * ∑ i, (((h i).1 *ᵥ v) j / v j + (((h i)⁻¹).1 *ᵥ v) j / v j) : ℂ).re
  have hΦ : Continuous Φ := by
    have h1 : ∀ i, Continuous fun h : Fin k → SU2 => ((h i).1 *ᵥ v) j := fun i =>
      (continuous_apply j).comp ((continuous_subtype_val.comp (continuous_apply i)).matrix_mulVec continuous_const)
    have h2 : ∀ i, Continuous fun h : Fin k → SU2 => (((h i)⁻¹).1 *ᵥ v) j := fun i =>
      (continuous_apply j).comp ((continuous_subtype_val.comp (continuous_apply i).inv).matrix_mulVec continuous_const)
    exact Complex.continuous_re.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((h1 i).div_const _).add ((h2 i).div_const _)))
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hΦ1 : Φ 1 = 1 := by
    have : (1 / (2 * k) * ∑ i : Fin k, ((((1 : Fin k → SU2) i).1 *ᵥ v) j / v j + ((((1 : Fin k → SU2) i)⁻¹).1 *ᵥ v) j / v j) : ℂ) = 1 := by
      simp [hj]; field_simp; ring
    simp only [Φ, this, Complex.one_re]
  obtain ⟨N, hN, hNc⟩ : ∃ N : ℕ, 1 ≤ N ∧ c < Φ (g ^ N) := by
    have h1 : ∀ᶠ h in 𝓝 (1 : Fin k → SU2), c < Φ h :=
      hΦ.continuousAt.eventually (lt_mem_nhds (by rw [hΦ1]; exact hc))
    have h2 := (mapClusterPt_one_atTop_pow g).frequently h1
    obtain ⟨N, h3, h4⟩ := (h2.and_eventually (eventually_ge_atTop 1)).exists
    exact ⟨N, h4, h3⟩
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = 1 / (2 * k) * ∑ i, (l i ^ N + (l i)⁻¹ ^ N) := ⟨_, rfl⟩
  have hAΦ : Φ (g ^ N) = A.re := by
    have : ∀ i, (((g ^ N) i).1 *ᵥ v) j / v j + ((((g ^ N) i)⁻¹).1 *ᵥ v) j / v j = l i ^ N + (l i)⁻¹ ^ N := by
      intro i
      have e1 := pow_vec (hl i) N
      have e2 := inv_vec hv e1
      rw [Pi.pow_apply, e1, e2]
      simp [hj]
    simp only [Φ, this, hA]
  have hT : ∀ x, markov g (F v N) x = A * F v N x := by
    intro x
    unfold markov
    simp only [fun i => F_mul (hl i) N x, fun i => F_mul (inv_vec hv (hl i)) N x]
    rw [hA, mul_assoc, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : ∫ x, F v N x ∂μ = 0 := by
    have h1 := integral_mul_left_eq_self (μ := μ) (F v N) (d (Real.pi / N))
    simp only [F_d v (by omega : 0 < N), integral_neg] at h1
    exact self_eq_neg.1 h1.symm
  have hg := hgap (F v N) (F_cont v N) h0
  have hpos : 0 < ∫ x, ‖F v N x‖ ^ 2 ∂μ := by
    obtain ⟨x, hx⟩ := F_ne hv N
    exact ((F_cont v N).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun _ => by positivity) (x := x) (by positivity)
  have he : ∀ x, (markov g (F v N) x * star (F v N x)).re = A.re * ‖F v N x‖ ^ 2 := by
    intro x
    rw [hT, mul_assoc]
    have : F v N x * star (F v N x) = ((‖F v N x‖ ^ 2 : ℝ) : ℂ) := by
      simpa using Complex.mul_conj' (F v N x)
    rw [this, Complex.re_mul_ofReal]
  simp only [he, integral_const_mul] at hg
  have := le_of_mul_le_mul_right hg hpos
  linarith
