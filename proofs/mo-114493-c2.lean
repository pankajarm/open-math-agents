import OMAStatements.S_mo_114493_c2
import Mathlib

namespace CoronaNaive
open OMA.S_mo_114493_c2

lemma necessary {k n : ℕ} {Ω : Set (Fin k → ℂ)} (hne : Ω.Nonempty)
    {f : Fin n → (Fin k → ℂ) → ℂ} (h : Solvable Ω f) : BoundedBelow Ω f := by
  obtain ⟨g, hg, hfg⟩ := h
  choose M hM using fun i => (hg i).2
  obtain ⟨z₀, hz₀⟩ := hne
  have hM0 : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hM i z₀ hz₀)
  have hS : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ => hM0 i
  refine ⟨1 / (1 + ∑ i, M i), by positivity, fun z hz => ?_⟩
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = ‖∑ i, f i z * g i z‖ := by rw [hfg z hz]; simp
    _ ≤ ∑ i, ‖f i z * g i z‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖f i z‖ * (1 + ∑ j, M j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have := Finset.single_le_sum (fun j _ => hM0 j) (Finset.mem_univ i)
        linarith [hM i z hz]
    _ = _ := by rw [Finset.sum_mul]

lemma single {k : ℕ} {Ω : Set (Fin k → ℂ)} {f : Fin 1 → (Fin k → ℂ) → ℂ}
    (hf : ∀ i, BddHol Ω (f i)) (h : BoundedBelow Ω f) : Solvable Ω f := by
  obtain ⟨δ, hδ, h⟩ := h
  have h' : ∀ z ∈ Ω, δ ≤ ‖f 0 z‖ := fun z hz => by simpa using h z hz
  have h0 : ∀ z ∈ Ω, f 0 z ≠ 0 := fun z hz => norm_pos_iff.1 (hδ.trans_le (h' z hz))
  refine ⟨fun _ z => (f 0 z)⁻¹, fun _ => ⟨(hf 0).1.inv h0, δ⁻¹, fun z hz => ?_⟩, fun z hz => ?_⟩
  · rw [norm_inv]
    exact inv_anti₀ hδ (h' z hz)
  · simpa using mul_inv_cancel₀ (h0 z hz)

lemma naive {k : ℕ} (hk : 1 ≤ k) {Ω : Set (Fin k → ℂ)} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (n : ℕ) :
    ∃ f : Fin n → (Fin k → ℂ) → ℂ, (∀ i, BddHol Ω (f i)) ∧
        (∀ i, ∀ z ∈ Ω, f i z ≠ 0) ∧ ¬ Solvable Ω f := by
  let j : Fin k := ⟨0, hk⟩
  let D : Set ℂ := (fun z : Fin k → ℂ => z j) '' Ω
  have hDo : IsOpen D := isOpenMap_eval j _ ho
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hDR : ∀ w ∈ D, ‖w‖ ≤ R := by
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_le_pi_norm z j).trans (hR z hz)
  have hex : ∃ a ∈ closure D, a ∉ D := by
    by_contra hcon
    push Not at hcon
    have hcl : IsClosed D := closure_subset_iff_isClosed.1 hcon
    rcases isClopen_iff.1 ⟨hcl, hDo⟩ with h | h
    · exact (hne.image _).ne_empty h
    · have := hDR ((|R| + 1 : ℝ) : ℂ) (h ▸ Set.mem_univ _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
      linarith [le_abs_self R]
  obtain ⟨a, ha, haD⟩ := hex
  refine ⟨fun _ z => z j - a, fun _ => ⟨?_, R + ‖a‖, fun z hz => ?_⟩, fun _ z hz h0 => ?_, ?_⟩
  · exact ((differentiable_apply (𝕜 := ℂ) j).sub_const a).differentiableOn
  · exact (norm_sub_le _ _).trans (by linarith [hDR _ ⟨z, hz, rfl⟩])
  · exact haD ⟨z, hz, sub_eq_zero.1 h0⟩
  · intro hs
    obtain ⟨δ, hδ, h⟩ := necessary hne hs
    obtain ⟨w, ⟨z, hz, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 ha (δ / (n + 1)) (by positivity)
    have h1 := h z hz
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity)] at hw
    nlinarith [norm_nonneg (z j - a)]

end CoronaNaive

theorem OMA.solution : type_of% @OMA.S_mo_114493_c2.main := by
  intro k hk Ω ho hb hne
  exact ⟨fun n _ => CoronaNaive.naive hk ho hb hne n, fun n f _ h => CoronaNaive.necessary hne h,
    fun f hf => ⟨CoronaNaive.necessary hne, CoronaNaive.single hf⟩⟩
