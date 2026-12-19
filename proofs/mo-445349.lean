import OMAStatements.S_mo_445349
import Mathlib

namespace OMA.W3002.A

open OMA.S_mo_445349

theorem sigma_const (n k : ℕ) (t : ℝ) :
    sigma k (fun _ : Fin n => t) = (n.choose k : ℝ) * t ^ k := by
  unfold sigma
  rw [Finset.sum_congr rfl (fun s hs => by
    rw [Finset.prod_const, (Finset.mem_powersetCard.1 hs).2])]
  simp [Finset.card_powersetCard]

theorem const_mem_gamma (n k : ℕ) (hk : k ≤ n) (t : ℝ) (ht : 0 < t) :
    (fun _ : Fin n => t) ∈ gamma n k := by
  unfold gamma
  have hpos : ∀ s : ℝ, 0 < s → (fun _ : Fin n => s) ∈ {l : Fin n → ℝ | 0 < sigma k l} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, sigma_const]
    have : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    positivity
  let S := (fun s : ℝ => (fun _ : Fin n => s)) '' Set.uIcc t 1
  have hS : IsPreconnected S :=
    isPreconnected_uIcc.image _ (continuous_pi fun _ => continuous_id).continuousOn
  have h1 : (fun _ : Fin n => (1 : ℝ)) ∈ S := ⟨1, Set.right_mem_uIcc, rfl⟩
  have ht' : (fun _ : Fin n => t) ∈ S := ⟨t, Set.left_mem_uIcc, rfl⟩
  have hsub : S ⊆ {l | 0 < sigma k l} := by
    rintro _ ⟨s, hs, rfl⟩
    apply hpos
    exact lt_of_lt_of_le (lt_inf_iff.2 ⟨ht, one_pos⟩) hs.1
  exact hS.subset_connectedComponentIn h1 hsub ht'

theorem finrank_tangent {n : ℕ} (p : Sphere n) : Module.finrank ℝ (Tangent p) = n := by
  have : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_sphere one_ne_zero p)

noncomputable def basisT {n : ℕ} (p : Sphere n) : OrthonormalBasis (Fin n) ℝ (Tangent p) :=
  (stdOrthonormalBasis ℝ (Tangent p)).reindex (finCongr (finrank_tangent p))

theorem schouten_const {n : ℕ} (c : ℝ) (p : Sphere n) (a b : Tangent p) :
    schouten (fun _ : Ambient n => c) p a b = inner ℝ a b / 2 := by
  simp [schouten]
  exact Or.inl (Or.inr ContinuousLinearMap.opNorm_zero)

theorem solves_const {n : ℕ} (k : ℕ) (hk : k ≤ n) (c : ℝ) (hc : 0 < c) :
    Solves k (fun _ => (n.choose k : ℝ) * (1 / (2 * metricScale n c)) ^ k)
      (fun _ : Sphere n => c) := by
  have hms : 0 < metricScale n c := Real.rpow_pos_of_pos hc _
  refine ⟨fun _ => hc, fun _ => c, contDiff_const, fun _ => rfl, fun p => ?_⟩
  refine ⟨basisT p, fun _ => 1 / (2 * metricScale n c), ?_,
    const_mem_gamma n k hk _ (by positivity), sigma_const _ _ _⟩
  intro i j
  rw [schouten_const]
  field_simp

theorem aux : ∀ (n k : ℕ), 3 ≤ n → 2 ≤ k → k ≤ n →
    ∀ μ : MeasureTheory.Measure (Sphere n), ¬ HasKernel k μ := by
  intro n k hn _ hkn μ ⟨G, hG⟩
  let x0 : Sphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  have key : ∀ c : ℝ, 0 < c →
      c = (∫ y, G x0 y ∂μ) * ((n.choose k : ℝ) * (1 / (2 * metricScale n c)) ^ k) := by
    intro c hc
    have := (hG _ _ (solves_const k hkn c hc) x0).2
    rw [MeasureTheory.integral_mul_const] at this
    exact this
  have h1 := key 1 one_pos
  have h2 := key 2 two_pos
  have hm1 : metricScale n 1 = 1 := by simp [metricScale]
  have hm2 : 1 ≤ metricScale n 2 := by
    unfold metricScale
    apply Real.one_le_rpow (by norm_num)
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_nonneg (by norm_num)
    linarith
  rw [hm1] at h1
  have hB : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  set I := ∫ y, G x0 y ∂μ
  set m2 := metricScale n 2
  have hle : (1 / (2 * m2)) ^ k ≤ (1 / (2 * 1 : ℝ)) ^ k := by
    apply pow_le_pow_left₀ (by positivity)
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hpos : 0 < (1 / (2 * m2)) ^ k := by positivity
  have hI : 0 < I := by
    by_contra hI
    push Not at hI
    have : I * ((n.choose k : ℝ) * (1 / (2 * 1 : ℝ)) ^ k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hI (by positivity)
    linarith
  have : I * ((n.choose k : ℝ) * (1 / (2 * m2)) ^ k) ≤
      I * ((n.choose k : ℝ) * (1 / (2 * 1 : ℝ)) ^ k) := by
    apply mul_le_mul_of_nonneg_left _ hI.le
    exact mul_le_mul_of_nonneg_left hle hB.le
  linarith

end OMA.W3002.A

theorem OMA.solution : type_of% @OMA.S_mo_445349.main := OMA.W3002.A.aux
