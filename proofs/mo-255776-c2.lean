import OMAStatements.S_mo_255776_c2
import Mathlib

namespace K255776
open OMA.S_mo_255776_c2 Polynomial Filter

lemma cov (p : ℂ[X]) (hp : 0 < p.natDegree) (B : Set ℂ)
    (hB : ∀ z, p.derivative.eval z = 0 → p.eval z ∈ B) : IsCoveringMapOn (fun z => p.eval z) Bᶜ := by
  apply IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · refine IsProperMap.isClosedMap ((isProperMap_iff_tendsto_cocompact).2 ⟨p.continuous, ?_⟩)
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.1 hp) tendsto_norm_cobounded_atTop
  · intro x _
    have hne : p - C x ≠ 0 := by
      intro h
      have := congrArg natDegree h
      rw [natDegree_sub_C, natDegree_zero] at this
      omega
    refine (finite_setOf_isRoot hne).subset fun z hz => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    simp [hz]
  · intro z hz
    have hd : p.derivative.eval z ≠ 0 := fun h => hz (hB z h)
    have h := (p.hasStrictDerivAt z).hasStrictFDerivAt_equiv hd
    exact ⟨h.toOpenPartialHomeomorph _, h.mem_toOpenPartialHomeomorph_source, rfl⟩

lemma part1 (p : Polynomial ℂ) (S : Set ℂ) (hp : 0 < p.natDegree) (hS : S.Finite) :
    ∃ B : Set ℂ, B.Finite ∧ (∀ z ∈ S, p.eval z ∈ B) ∧ IsCoveringMapOn (fun z => p.eval z) Bᶜ ∧
        IsCoveringMap (Bᶜ.restrictPreimage (fun z => p.eval z)) := by
  have hd : derivative p ≠ 0 := fun h => by
    have := natDegree_eq_zero_of_derivative_eq_zero h; omega
  have hc := cov p hp ((fun z => p.eval z) '' S ∪ (fun z => p.eval z) '' {z | p.derivative.eval z = 0})
    fun z hz => Or.inr ⟨z, hz, rfl⟩
  refine ⟨_, (hS.image _).union ((finite_setOf_isRoot hd).image _), fun z hz => Or.inl ⟨z, hz, rfl⟩, hc,
    hc.isCoveringMap_restrictPreimage⟩

lemma notcov : ¬ IsCoveringMap sq := by
  intro h
  have h1 := h ⟨1, one_ne_zero⟩
  obtain ⟨_, U, hxU, hU, _, H, hH⟩ := h1
  have hsub : Subsingleton (sq ⁻¹' {(⟨1, one_ne_zero⟩ : {w : ℂ // w ≠ 0})}) := by
    constructor
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ea : a.1 ^ 2 = 1 := congrArg Subtype.val ha
    have eb : b.1 ^ 2 = 1 := congrArg Subtype.val hb
    have fa : a.1 = -1 := by
      have : (a.1 - 1) * (a.1 + 1) = 0 := by linear_combination ea
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) a.2.2
      · exact eq_neg_of_add_eq_zero_left h
    have fb : b.1 = -1 := by
      have : (b.1 - 1) * (b.1 + 1) = 0 := by linear_combination eb
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) b.2.2
      · exact eq_neg_of_add_eq_zero_left h
    exact Subtype.ext (Subtype.ext (fa.trans fb.symm))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hxU
  set δ : ℝ := min (ε / 4) 1 with hδ
  have hδp : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδe : δ ≤ ε / 4 := min_le_left _ _
  set s : ℂ := 1 + (δ : ℂ) with hs
  have hs0 : s ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hs] at this; linarith
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs] at this; linarith
  have hm0 : -s ≠ 0 := neg_ne_zero.2 hs0
  have hm1 : -s ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs] at this; linarith
  let a : {z : ℂ // z ≠ 0 ∧ z ≠ 1} := ⟨s, hs0, hs1⟩
  let b : {z : ℂ // z ≠ 0 ∧ z ≠ 1} := ⟨-s, hm0, hm1⟩
  have hab : sq a = sq b := Subtype.ext (by change s ^ 2 = (-s) ^ 2; ring)
  have haU : sq a ∈ U := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist (s ^ 2) 1 < ε
    rw [Complex.dist_eq]
    have e : s ^ 2 - 1 = ((2 * δ + δ ^ 2 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith
  have hbU : sq b ∈ U := hab ▸ haU
  have := congrArg (fun x => x.1.1) (H.injective (Prod.ext (Subtype.ext (by rw [hH, hH]; exact hab)) (Subsingleton.elim _ _) : H ⟨a, haU⟩ = H ⟨b, hbU⟩))
  simp only [a, b] at this
  have h2 : s = 0 := by linear_combination (1 / 2 : ℂ) * this
  exact hs0 h2

end K255776

open K255776 in
theorem OMA.solution : type_of% @OMA.S_mo_255776_c2.main := by
  refine ⟨part1, ?_, ?_, notcov, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hw hz.symm
    by_cases h1 : z = 1
    · refine ⟨⟨-1, by norm_num, by norm_num⟩, Subtype.ext ?_⟩
      simp [OMA.S_mo_255776_c2.sq, ← hz, h1]
    · exact ⟨⟨z, hz0, h1⟩, Subtype.ext hz⟩
  · intro z
    refine ⟨by simpa using hasDerivAt_pow 2 z.1, mul_ne_zero two_ne_zero z.2.1⟩
  · have h := cov (Polynomial.X ^ 2) (by simp) {0, 1} (fun z hz => by
      simp at hz; simp [hz])
    have e : ({0, 1} : Set ℂ)ᶜ = {w | w ≠ 0 ∧ w ≠ 1} := by ext w; simp
    rw [e] at h
    simpa using h
  · intro z hz
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hz ⊢
    refine ⟨fun h => hz.1 (by rw [h]; ring), fun h => hz.2 (by rw [h]; ring)⟩
