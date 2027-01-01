import OMAStatements.S_arxiv_2007_15496_c2
import Mathlib

namespace HallinFree

open MeasureTheory OMA.S_arxiv_2007_15496_c2

lemma slice {d : ℕ} (P : Measure (Point d)) (hP : P ≪ volume) (w : Point d) (hw : w ≠ 0) (c : ℝ) :
    P {x | inner ℝ x w = c} = 0 := by
  apply hP
  by_cases hex : ∃ x0 : Point d, inner ℝ x0 w = c
  · obtain ⟨x0, hx0⟩ := hex
    set s : AffineSubspace ℝ (Point d) := AffineSubspace.mk' x0 (LinearMap.ker (innerSL ℝ w).toLinearMap)
    have hs : s ≠ ⊤ := by
      intro h
      have h1 : s.direction = ⊤ := by rw [h]; exact AffineSubspace.direction_top _ _ _
      rw [AffineSubspace.direction_mk'] at h1
      have : w ∈ LinearMap.ker (innerSL ℝ w).toLinearMap := by rw [h1]; trivial
      simp at this
      exact hw this
    refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_affineSubspace volume s hs)
    have hx' : inner ℝ x w = c := hx
    change x ∈ AffineSubspace.mk' x0 _
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    simp only [vsub_eq_sub, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right]
    rw [real_inner_comm, hx', real_inner_comm, hx0, sub_self]
  · have : {x : Point d | inner ℝ x w = c} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => hex ⟨x, h⟩
    rw [this]; simp

lemma hyper {n d : ℕ} (P : Measure (Point d)) [IsProbabilityMeasure P] (hP : P ≪ volume) (w : Fin n → Point d)
    (i0 : Fin n) (hw : w i0 ≠ 0) :
    (Measure.pi fun _ : Fin n => P) {z | ∑ i, inner ℝ (z i) (w i) = (0 : ℝ)} = 0 := by
  obtain _ | n := n
  · exact i0.elim0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) i0
  set S : Set (Point d × (Fin n → Point d)) :=
    {y | inner ℝ y.1 (w i0) + ∑ j, inner ℝ (y.2 j) (w (i0.succAbove j)) = (0 : ℝ)} with hS
  have hSm : MeasurableSet S := by
    apply measurableSet_eq_fun _ measurable_const
    fun_prop
  have hpre : {z : Fin (n+1) → Point d | ∑ i, inner ℝ (z i) (w i) = (0 : ℝ)} =
      (MeasurableEquiv.piFinSuccAbove (fun _ => Point d) i0) ⁻¹' S := by
    ext z
    simp only [Set.mem_setOf_eq, hS, Set.mem_preimage]
    rw [Fin.sum_univ_succAbove _ i0]
    rfl
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet, ← Measure.prod_swap,
    Measure.map_apply measurable_swap hSm, Measure.measure_prod_null (measurable_swap hSm)]
  refine Filter.Eventually.of_forall fun y => ?_
  have := slice P hP (w i0) hw (-∑ j, inner ℝ (y j) (w (i0.succAbove j)))
  refine measure_mono_null (fun x hx => ?_) this
  have hx' : inner ℝ x (w i0) + ∑ j, inner ℝ (y j) (w (i0.succAbove j)) = (0 : ℝ) := hx
  simp only [Set.mem_setOf_eq]; linarith

lemma tie {n d : ℕ} (grid : Fin n → Point d) (hg : Function.Injective grid)
    (P : Measure (Point d)) [IsProbabilityMeasure P] (hP : P ≪ volume) (p q : Equiv.Perm (Fin n)) (hpq : p ≠ q) :
    (Measure.pi fun _ : Fin n => P) ({z | IsAssignment grid z p} ∩ {z | IsAssignment grid z q}) = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i, p i ≠ q i := by
    by_contra h; push Not at h; exact hpq (Equiv.ext h)
  refine measure_mono_null ?_ (hyper P hP (fun i => grid (p i) - grid (q i)) i0 (sub_ne_zero.2 fun h => hi0 (hg h)))
  rintro z ⟨h1, h2⟩
  have he : ∑ i, dist (z i) (grid (p i)) ^ 2 = ∑ i, dist (z i) (grid (q i)) ^ 2 := le_antisymm (h1 q) (h2 p)
  have hn : ∑ i, ‖grid (p i)‖ ^ 2 = ∑ i, ‖grid (q i)‖ ^ 2 := by
    rw [Equiv.sum_comp p (fun j => ‖grid j‖ ^ 2), Equiv.sum_comp q (fun j => ‖grid j‖ ^ 2)]
  simp only [dist_eq_norm, norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, hn, ← Finset.mul_sum] at he
  simp only [Set.mem_setOf_eq, inner_sub_right, Finset.sum_sub_distrib]
  linarith

lemma meas {n d : ℕ} (grid : Fin n → Point d) (p : Equiv.Perm (Fin n)) :
    MeasurableSet {z | IsAssignment grid z p} := by
  simp only [IsAssignment, Set.setOf_forall]
  refine MeasurableSet.iInter fun q => measurableSet_le ?_ ?_ <;> fun_prop

lemma perm_inv {n d : ℕ} (grid : Fin n → Point d) (P : Measure (Point d)) [IsProbabilityMeasure P]
    (p : Equiv.Perm (Fin n)) :
    (Measure.pi fun _ : Fin n => P) {z | IsAssignment grid z p} =
      (Measure.pi fun _ : Fin n => P) {z | IsAssignment grid z 1} := by
  have hmp := measurePreserving_arrowCongr' (fun _ : Fin n => P) (fun _ : Fin n => P) p (MeasurableEquiv.refl _)
    (fun _ => MeasurePreserving.id P)
  rw [← hmp.measure_preimage (meas grid 1).nullMeasurableSet]
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_preimage, IsAssignment]
  have e : ∀ q : Equiv.Perm (Fin n), ∑ i, dist ((MeasurableEquiv.arrowCongr' p (MeasurableEquiv.refl (Point d))) z i)
      (grid (q i)) ^ 2 = ∑ i, dist (z i) (grid ((p.trans q) i)) ^ 2 := by
    intro q
    rw [← Equiv.sum_comp p]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (MeasurableEquiv.arrowCongr' p (MeasurableEquiv.refl (Point d))) z (p i) = z (p.symm (p i)) := rfl
    rw [this]; simp
  simp only [e]
  constructor
  · intro h q; exact h _
  · intro h q
    have := h (p.symm.trans q)
    rwa [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans] at this

lemma exists_opt {n d : ℕ} (grid z : Fin n → Point d) : ∃ p, IsAssignment grid z p := by
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun q => ∑ i, dist (z i) (grid (q i)) ^ 2) ⟨1, Finset.mem_univ _⟩
  exact ⟨p, fun q => hp q (Finset.mem_univ _)⟩

lemma count {n d : ℕ} (grid : Fin n → Point d) (hg : Function.Injective grid)
    (P : Measure (Point d)) [IsProbabilityMeasure P] (hP : P ≪ volume) (C : Finset (Equiv.Perm (Fin n))) :
    (Measure.pi fun _ : Fin n => P) {z | ∃ p ∈ C, IsAssignment grid z p} =
      C.card * (Measure.pi fun _ : Fin n => P) {z | IsAssignment grid z 1} := by
  have : {z : Fin n → Point d | ∃ p ∈ C, IsAssignment grid z p} = ⋃ p ∈ C, {z | IsAssignment grid z p} := by
    ext z; simp
  rw [this, measure_biUnion_finset₀ (fun p _ q _ h => tie grid hg P hP p q h)
    (fun p _ => (meas grid p).nullMeasurableSet)]
  simp [perm_inv grid P]

end HallinFree

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15496_c2.main := by
  intro n d grid hg P _ hP
  constructor
  · have h : ∀ᵐ z ∂(MeasureTheory.Measure.pi fun _ : Fin n => P), ∀ p q : Equiv.Perm (Fin n), p ≠ q →
        ¬ (OMA.S_arxiv_2007_15496_c2.IsAssignment grid z p ∧ OMA.S_arxiv_2007_15496_c2.IsAssignment grid z q) := by
      rw [MeasureTheory.ae_all_iff]; intro p
      rw [MeasureTheory.ae_all_iff]; intro q
      by_cases hpq : p = q
      · simp [hpq]
      · rw [MeasureTheory.ae_iff]
        refine MeasureTheory.measure_mono_null (fun z hz => ?_) (HallinFree.tie grid hg P hP p q hpq)
        simpa [hpq] using hz
    filter_upwards [h] with z hz
    obtain ⟨p, hp⟩ := HallinFree.exists_opt grid z
    exact ⟨p, hp, fun q hq => by by_contra hne; exact hz q p hne ⟨hq, hp⟩⟩
  · intro C
    have h1 := HallinFree.count grid hg P hP Finset.univ
    have huniv : {z : Fin n → OMA.S_arxiv_2007_15496_c2.Point d | ∃ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        OMA.S_arxiv_2007_15496_c2.IsAssignment grid z p} = Set.univ := by
      ext z; simpa using HallinFree.exists_opt grid z
    rw [huniv, MeasureTheory.measure_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [HallinFree.count grid hg P hP C, ENNReal.div_eq_inv_mul, mul_comm]
    congr 1
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1.symm)
