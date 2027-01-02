import OMAStatements.S_arxiv_2611_27153_c2
import Mathlib

namespace LorFin

open MeasureTheory
open scoped ENNReal NNReal
open OMA.S_arxiv_2611_27153_c2

/-- The integral inside the Lorentz norm, for a distribution function `d`. -/
noncomputable def phi (p q : ℝ) (d : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ (q - 1)) * d s ^ (q / p)

lemma phi_scale (p q : ℝ) (d : ℝ → ℝ≥0∞) (hd : Measurable d) {C : ℝ} (hC : 0 < C) :
    phi p q (fun s => d (s / C)) = ENNReal.ofReal (C ^ q) * phi p q d := by
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (q - 1)) * d s ^ (q / p) := by fun_prop
  have hC' : C⁻¹ ≠ 0 := (inv_pos.mpr hC).ne'
  have h1 : Measure.map (fun s : ℝ => C⁻¹ * s) (volume.restrict (Set.Ioi 0)) =
      ENNReal.ofReal C • volume.restrict (Set.Ioi 0) := by
    have h2 := Real.map_volume_mul_left hC'
    have h3 : (fun s : ℝ => C⁻¹ * s) ⁻¹' (Set.Ioi 0) = Set.Ioi 0 := by
      ext s; simp [hC]
    rw [← Measure.restrict_smul]
    rw [inv_inv, abs_of_pos hC] at h2
    rw [← h2, Measure.restrict_map (by fun_prop) measurableSet_Ioi, h3]
  have h4 : ∫⁻ s in Set.Ioi (0 : ℝ), (ENNReal.ofReal ((C⁻¹ * s) ^ (q - 1)) *
      d (C⁻¹ * s) ^ (q / p)) = ENNReal.ofReal C * phi p q d := by
    rw [phi, ← smul_eq_mul, ← lintegral_smul_measure, ← h1, lintegral_map hm (by fun_prop)]
  have h5 : phi p q (fun s => d (s / C)) = ENNReal.ofReal (C ^ (q - 1)) *
      ∫⁻ s in Set.Ioi (0 : ℝ), (ENNReal.ofReal ((C⁻¹ * s) ^ (q - 1)) * d (C⁻¹ * s) ^ (q / p)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, phi]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (0 : ℝ) < s := hs
    have e : s ^ (q - 1) = C ^ (q - 1) * (C⁻¹ * s) ^ (q - 1) := by
      rw [← Real.mul_rpow hC.le (by positivity), mul_inv_cancel_left₀ hC.ne']
    rw [div_eq_inv_mul, e, ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [h5, h4, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← Real.rpow_add_one hC.ne', sub_add_cancel]

/-- Comparison of distribution functions gives comparison of the integrals. -/
lemma phi_le {ι : Type} [Fintype ι] (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (K : ℝ≥0) {C : ℝ}
    (hC : 0 < C) : ∃ B : ℝ≥0, ∀ (d : ℝ → ℝ≥0∞) (D : ι → ℝ → ℝ≥0∞), (∀ i, Measurable (D i)) →
      (∀ s, 0 < s → d s ≤ K * ∑ i, D i (s / C)) → phi p q d ≤ B * ∑ i, phi p q (D i) := by
  have hr : 0 < q / p := div_pos hq hp
  set N : ℝ≥0 := (Fintype.card ι : ℝ≥0)
  refine ⟨(K * N) ^ (q / p) * (C ^ q).toNNReal, fun d D hD h => ?_⟩
  have h1 : ∀ s, 0 < s → d s ^ (q / p) ≤
      ((K * N : ℝ≥0) : ℝ≥0∞) ^ (q / p) * ∑ i, D i (s / C) ^ (q / p) := by
    intro s hs
    have hsup : ∑ i, D i (s / C) ≤ N * Finset.univ.sup fun i => D i (s / C) := by
      calc ∑ i, D i (s / C) ≤ ∑ _i : ι, Finset.univ.sup fun i => D i (s / C) :=
            Finset.sum_le_sum fun i hi => Finset.le_sup (f := fun i => D i (s / C)) hi
        _ = _ := by simp [N]
    have hsup2 : (Finset.univ.sup fun i => D i (s / C)) ^ (q / p) ≤
        ∑ i, D i (s / C) ^ (q / p) := by
      rcases isEmpty_or_nonempty ι with he | he
      · simp [hr]
      · obtain ⟨i, hi, h2⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          fun i => D i (s / C)
        rw [h2]
        exact Finset.single_le_sum (f := fun i => D i (s / C) ^ (q / p))
          (fun _ _ => zero_le) hi
    calc d s ^ (q / p) ≤ (K * (N * Finset.univ.sup fun i => D i (s / C))) ^ (q / p) :=
          ENNReal.rpow_le_rpow ((h s hs).trans (by gcongr)) hr.le
      _ = ((K * N : ℝ≥0) : ℝ≥0∞) ^ (q / p) *
          (Finset.univ.sup fun i => D i (s / C)) ^ (q / p) := by
          rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.coe_mul]
      _ ≤ _ := by gcongr
  have h2 : phi p q d ≤ ((K * N : ℝ≥0) : ℝ≥0∞) ^ (q / p) *
      ∑ i, phi p q (fun s => D i (s / C)) := by
    unfold phi
    rw [← lintegral_finsetSum _ (fun i _ => by have := hD i; fun_prop),
      ← lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => by have := hD i; fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    gcongr
    exact h1 s hs
  refine h2.trans (le_of_eq ?_)
  simp only [phi_scale p q _ (hD _) hC, ← Finset.mul_sum]
  rw [← mul_assoc, ENNReal.coe_mul ((K * N) ^ (q / p)), ENNReal.coe_rpow_of_nonneg _ hr.le]
  rfl

/-- Distribution function. -/
noncomputable def dist' {Ω X : Type} [MeasurableSpace Ω] [NormedAddCommGroup X] (μ : Measure Ω)
    (f : Ω → X) (s : ℝ) : ℝ≥0∞ := μ {x | s < ‖f x‖}

lemma dist_meas {Ω X : Type} [MeasurableSpace Ω] [NormedAddCommGroup X] (μ : Measure Ω)
    (f : Ω → X) : Measurable (dist' μ f) :=
  Antitone.measurable fun _ _ h => measure_mono fun _ hx => lt_of_le_of_lt h hx

/-- Pointwise domination by a maximum gives domination of distribution functions. -/
lemma dist_dom {Ω X : Type} {ι : Type} [Fintype ι] {Y : ι → Type} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [∀ i, NormedAddCommGroup (Y i)] (μ : Measure Ω) (f : Ω → X)
    (g : ∀ i, Ω → Y i) {C : ℝ} (hC : 0 < C) (h : ∀ x, f x ≠ 0 → ∃ i, ‖f x‖ ≤ C * ‖g i x‖) (s : ℝ)
    (hs : 0 < s) : dist' μ f s ≤ ((1 : ℝ≥0) : ℝ≥0∞) * ∑ i, dist' μ (g i) (s / C) := by
  rw [ENNReal.coe_one, one_mul]
  refine (measure_mono (t := ⋃ i, {x | s / C < ‖g i x‖}) fun x hx => ?_).trans
    (measure_iUnion_fintype_le _ _)
  have hx' : s < ‖f x‖ := hx
  obtain ⟨i, hi⟩ := h x (norm_pos_iff.mp (hs.trans hx'))
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  change s / C < ‖g i x‖
  rw [div_lt_iff₀ hC]; linarith

/-- The embedding property written with the integrals instead of the norms. -/
lemma embeds_iff (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (p q : ℝ) (hp : 0 < p)
    (hq : 0 < q) : Embeds X p q ↔
    ∃ T : (ℕ →₀ X) →ₗ[ℝ] (ℝ → X), (∀ u, StronglyMeasurable (T u)) ∧
      ∃ K : ℝ≥0, ∀ u : ℕ →₀ X,
        phi p q (dist' Measure.count u) ≤
          K * phi p q (dist' (volume.restrict (Set.Ioo (0 : ℝ) 1)) (T u)) ∧
        phi p q (dist' (volume.restrict (Set.Ioo (0 : ℝ) 1)) (T u)) ≤
          K * phi p q (dist' Measure.count u) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ (K A B : ℝ≥0∞), A ≤ K ^ q * B ↔
      (ENNReal.ofReal p * A) ^ (1 / q) ≤ K * (ENNReal.ofReal p * B) ^ (1 / q) := by
    intro K A B
    have e : K = (K ^ q) ^ (1 / q) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    conv_rhs => rw [e]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.rpow_le_rpow_iff (by positivity), mul_left_comm, ENNReal.mul_le_mul_iff_right hp0 hpt]
  constructor
  · rintro ⟨T, hT, c, C, hc, h⟩
    refine ⟨T, hT, max (c⁻¹ ^ q) (C ^ q), fun u => ⟨?_, ?_⟩⟩
    · have h1 := (h u).1
      have h2 : lorentz Measure.count p q u ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) *
          lorentz (volume.restrict (Set.Ioo (0 : ℝ) 1)) p q (T u) := by
        rw [ENNReal.coe_inv hc.ne']
        exact (ENNReal.mul_le_iff_le_inv (by simpa using hc.ne') ENNReal.coe_ne_top).mp h1
      refine ((key _ _ _).mpr h2).trans ?_
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.coe_rpow_of_nonneg _ hq.le]
      exact ENNReal.coe_le_coe.mpr (le_max_left _ _)
    · refine ((key _ _ _).mpr (h u).2).trans ?_
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.coe_rpow_of_nonneg _ hq.le]
      exact ENNReal.coe_le_coe.mpr (le_max_right _ _)
  · rintro ⟨T, hT, K, h⟩
    set L : ℝ≥0 := (K + 1) ^ (1 / q)
    have hL : 0 < L := NNReal.rpow_pos (by positivity)
    have hLq : ((L : ℝ≥0) : ℝ≥0∞) ^ q = ((K + 1 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_rpow_of_nonneg _ hq.le, ← NNReal.rpow_mul, one_div_mul_cancel hq.ne',
        NNReal.rpow_one]
    have hK : (K : ℝ≥0∞) ≤ ((L : ℝ≥0) : ℝ≥0∞) ^ q := by
      rw [hLq]; exact ENNReal.coe_le_coe.mpr (by simp)
    refine ⟨T, hT, L⁻¹, L, by positivity, fun u => ⟨?_, ?_⟩⟩
    · rw [ENNReal.coe_inv hL.ne', ENNReal.inv_mul_le_iff (by simpa using hL.ne') ENNReal.coe_ne_top]
      exact (key _ _ _).mp ((h u).1.trans (mul_le_mul_left hK _))
    · exact (key _ _ _).mp ((h u).2.trans (mul_le_mul_left hK _))

lemma phi_one (p q : ℝ) (hp : 0 < p) (hq : 0 < q) {C : ℝ} (hC : 0 < C) :
    ∃ B : ℝ≥0, ∀ {Ω X Y : Type} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedAddCommGroup Y]
      (μ : Measure Ω) (f : Ω → X) (g : Ω → Y), (∀ x, ‖f x‖ ≤ C * ‖g x‖) →
      phi p q (dist' μ f) ≤ B * phi p q (dist' μ g) := by
  obtain ⟨B, hB⟩ := phi_le (ι := Unit) p q hp hq 1 hC
  refine ⟨B, fun μ f g h => ?_⟩
  have := hB (dist' μ f) (fun _ => dist' μ g) (fun _ => dist_meas μ g)
    (dist_dom μ f (fun _ : Unit => g) hC fun x _ => ⟨(), h x⟩)
  simpa using this

/-- Glue `N` functions on `(0,1)` into one. -/
noncomputable def glue {N : ℕ} (g : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin N, if (i : ℝ) < N * t ∧ N * t < i + 1 then g i (N * t - i) else 0

lemma glue_at {N : ℕ} (g : Fin N → ℝ → ℝ) (t : ℝ) (i : Fin N) (h : (i : ℝ) < N * t)
    (h' : N * t < i + 1) : glue g t = g i (N * t - i) := by
  rw [glue, Finset.sum_eq_single i]
  · rw [if_pos ⟨h, h'⟩]
  · intro j _ hj
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have a1 : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 := h1.trans h'
    have a2 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := h.trans h2
    have b1 : (j : ℕ) < i + 1 := by exact_mod_cast a1
    have b2 : (i : ℕ) < j + 1 := by exact_mod_cast a2
    exact hj (Fin.ext (by omega))
  · simp

lemma glue_meas {N : ℕ} (g : Fin N → ℝ → ℝ) (hg : ∀ i, Measurable (g i)) :
    Measurable (glue g) := by
  unfold glue
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · have hl : Measurable fun t : ℝ => (N : ℝ) * t := by fun_prop
    exact (measurableSet_lt measurable_const hl).inter (measurableSet_lt hl measurable_const)
  · exact (hg i).comp (by fun_prop)

lemma vol_pre {N : ℕ} (hN : 0 < N) (i : ℝ) (s : Set ℝ) :
    volume ((fun t : ℝ => N * t - i) ⁻¹' s) = ENNReal.ofReal ((N : ℝ)⁻¹) * volume s := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have : (fun t : ℝ => N * t - i) ⁻¹' s = (fun t => (N : ℝ) * t) ⁻¹' ((fun t => t - i) ⁻¹' s) := rfl
  rw [this, Real.volume_preimage_mul_left hN'.ne', abs_of_pos (inv_pos.mpr hN')]
  congr 1
  simpa [sub_eq_add_neg] using measure_preimage_add_right volume (-i) s

lemma glue_ge {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ → ℝ) (hg : ∀ i, Measurable (g i)) (i : Fin N)
    (s : ℝ) : dist' (volume.restrict (Set.Ioo (0 : ℝ) 1)) (g i) s ≤
      (N : ℝ≥0) * dist' (volume.restrict (Set.Ioo (0 : ℝ) 1)) (glue g) s := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have m1 : MeasurableSet {x | s < ‖g i x‖} := measurableSet_lt measurable_const (hg i).norm
  have m2 : MeasurableSet {x | s < ‖glue g x‖} :=
    measurableSet_lt measurable_const (glue_meas g hg).norm
  unfold dist'
  rw [Measure.restrict_apply m1, Measure.restrict_apply m2]
  have h1 := vol_pre hN i ({x | s < ‖g i x‖} ∩ Set.Ioo 0 1)
  have h2 : (fun t : ℝ => N * t - i) ⁻¹' ({x | s < ‖g i x‖} ∩ Set.Ioo 0 1) ⊆
      {x | s < ‖glue g x‖} ∩ Set.Ioo 0 1 := by
    rintro t ⟨h3, h4, h5⟩
    have a1 : (i : ℝ) < N * t := by linarith
    have a2 : N * t < i + 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · change s < ‖glue g t‖
      rw [glue_at g t i a1 a2]; exact h3
    · have : 0 < N * t := (Nat.cast_nonneg _).trans_lt a1
      exact (mul_pos_iff_of_pos_left hN').mp this
    · have h6 : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
      have : N * t < N * 1 := by linarith
      exact lt_of_mul_lt_mul_left this hN'.le
  have h7 := measure_mono (μ := volume) h2
  rw [h1] at h7
  calc volume ({x | s < ‖g i x‖} ∩ Set.Ioo 0 1)
      = (N : ℝ≥0∞) * (ENNReal.ofReal ((N : ℝ)⁻¹) * volume ({x | s < ‖g i x‖} ∩ Set.Ioo 0 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hN'.le,
          mul_inv_cancel₀ hN'.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by
        rw [show (((N : ℝ≥0)) : ℝ≥0∞) = (N : ℝ≥0∞) by simp]
        gcongr

lemma glue_le {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ → ℝ) (hg : ∀ i, Measurable (g i))
    (s : ℝ) (hs : 0 < s) : dist' (volume.restrict (Set.Ioo (0 : ℝ) 1)) (glue g) s ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * ∑ i, dist' (volume.restrict (Set.Ioo (0 : ℝ) 1)) (g i) (s / 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have m2 : MeasurableSet {x | s < ‖glue g x‖} :=
    measurableSet_lt measurable_const (glue_meas g hg).norm
  rw [ENNReal.coe_one, one_mul, div_one]
  unfold dist'
  rw [Measure.restrict_apply m2]
  refine (measure_mono (t := ⋃ i : Fin N, (fun t : ℝ => N * t - i) ⁻¹'
    ({x | s < ‖g i x‖} ∩ Set.Ioo 0 1)) ?_).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  · rintro t ⟨h1, _⟩
    have h1' : s < ‖glue g t‖ := h1
    have hne : glue g t ≠ 0 := norm_pos_iff.mp (hs.trans h1')
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi' : (i : ℝ) < N * t ∧ N * t < i + 1 := by
      by_contra h; exact hi (if_neg h)
    refine Set.mem_iUnion.mpr ⟨i, ?_, ?_, ?_⟩
    · rw [glue_at g t i hi'.1 hi'.2] at h1'; exact h1'
    · linarith [hi'.1]
    · linarith [hi'.2]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [vol_pre hN, Measure.restrict_apply (measurableSet_lt measurable_const (hg i).norm)]
    have : ENNReal.ofReal ((N : ℝ)⁻¹) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by exact_mod_cast hN))
    calc _ ≤ 1 * volume ({x | s < ‖g i x‖} ∩ Set.Ioo 0 1) := by gcongr
      _ = _ := one_mul _

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]

/-- Equivalence of the norm of `X` and the maximum of the coordinates. -/
lemma coord_bounds {N : ℕ} (b : Module.Basis (Fin N) ℝ X) : ∃ C : ℝ, 0 < C ∧
    (∀ x i, ‖b.repr x i‖ ≤ C * ‖x‖) ∧ (∀ x, x ≠ 0 → ∃ i, ‖x‖ ≤ C * ‖b.repr x i‖) := by
  let e := b.equivFunL
  set A : ℝ := ‖(e : X →L[ℝ] (Fin N → ℝ))‖ with hA
  set B : ℝ := ‖(e.symm : (Fin N → ℝ) →L[ℝ] X)‖ with hB
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  refine ⟨A + B + 1, by positivity, fun x i => ?_, fun x hx => ?_⟩
  · have h1 : ‖b.repr x i‖ ≤ ‖e x‖ := norm_le_pi_norm (e x) i
    have h2 : ‖e x‖ ≤ A * ‖x‖ := (e : X →L[ℝ] (Fin N → ℝ)).le_opNorm x
    nlinarith [norm_nonneg x]
  · have hne : Nonempty (Fin N) := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hx (b.repr.injective (by ext i; exact h.elim i))
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖e x i‖
    refine ⟨i, ?_⟩
    have h1 : ‖e x‖ ≤ ‖e x i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi
    have h2 : ‖e.symm (e x)‖ ≤ B * ‖e x‖ := (e.symm : (Fin N → ℝ) →L[ℝ] X).le_opNorm _
    rw [e.symm_apply_apply] at h2
    change ‖x‖ ≤ (A + B + 1) * ‖e x i‖
    nlinarith [norm_nonneg (e x i), norm_nonneg (e x)]

lemma to_scalar (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h : Embeds X p q) : Embeds ℝ p q := by
  rw [embeds_iff _ p q hp hq] at h ⊢
  obtain ⟨T, hT, K, hK⟩ := h
  obtain ⟨e, he⟩ := exists_ne (0 : X)
  have he' : 0 < ‖e‖ := norm_pos_iff.mpr he
  set N := Module.finrank ℝ X
  have hN : 0 < N := Module.finrank_pos
  let b := Module.finBasis ℝ X
  obtain ⟨C, hC, hC1, hC2⟩ := coord_bounds b
  let inc : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ X) := Finsupp.mapRange.linearMap ((LinearMap.id).smulRight e)
  have hinc : ∀ a n, inc a n = a n • e := fun a n => by simp [inc]
  let J : (ℝ → X) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun f => glue fun (i : Fin N) t => b.repr (f t) i
      map_add' := fun f g => by
        funext t; simp only [glue, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      map_smul' := fun c f => by
        funext t; simp only [glue, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp }
  have hcm : ∀ u i, Measurable fun t => b.repr (T u t) i := by
    intro u i
    have hc : Continuous fun x : X => b.repr x i :=
      (continuous_apply i).comp b.equivFunL.continuous
    exact (hc.comp_stronglyMeasurable (hT u)).measurable
  obtain ⟨B1, hB1⟩ := phi_one p q hp hq he'
  obtain ⟨B2, hB2⟩ := phi_one p q hp hq (inv_pos.mpr he')
  obtain ⟨B3, hB3⟩ := phi_le (ι := Fin N) p q hp hq 1 one_pos
  obtain ⟨B4, hB4⟩ := phi_le (ι := Fin N) p q hp hq 1 hC
  obtain ⟨B5, hB5⟩ := phi_le (ι := Unit) p q hp hq N one_pos
  obtain ⟨B6, hB6⟩ := phi_one p q hp hq hC
  refine ⟨J ∘ₗ T ∘ₗ inc, fun a => (glue_meas _ (hcm (inc a))).stronglyMeasurable,
    max (B2 * (K * (B4 * (N * B5)))) (B3 * (N * (B6 * (K * B1)))), fun a => ⟨?_, ?_⟩⟩
  all_goals
    set ν := volume.restrict (Set.Ioo (0 : ℝ) 1)
    set G : Fin N → ℝ → ℝ := fun i t => b.repr (T (inc a) t) i with hG
    have hJ : (J ∘ₗ T ∘ₗ inc) a = glue G := rfl
    rw [hJ]
  · have s1 : phi p q (dist' Measure.count a) ≤ B2 * phi p q (dist' Measure.count (inc a)) :=
      hB2 _ _ _ fun n => by
        rw [hinc, norm_smul, mul_comm, mul_assoc, mul_inv_cancel₀ he'.ne', mul_one]
    have s2 := (hK (inc a)).1
    have s3 : phi p q (dist' ν (T (inc a))) ≤ B4 * ∑ i, phi p q (dist' ν (G i)) :=
      hB4 _ _ (fun i => dist_meas ν (G i))
        (dist_dom ν (T (inc a)) G hC fun t ht => hC2 _ ht)
    have s4 : ∀ i, phi p q (dist' ν (G i)) ≤ B5 * phi p q (dist' ν (glue G)) := fun i => by
      have := hB5 (dist' ν (G i)) (fun _ => dist' ν (glue G)) (fun _ => dist_meas ν _)
        (fun s _ => by simpa using glue_ge hN G (hcm (inc a)) i s)
      simpa using this
    have s5 : ∑ i, phi p q (dist' ν (G i)) ≤ N * (B5 * phi p q (dist' ν (glue G))) := by
      refine (Finset.sum_le_sum fun i _ => s4 i).trans (le_of_eq (by simp))
    calc _ ≤ (B2 : ℝ≥0∞) * (K * (B4 * (N * (B5 * phi p q (dist' ν (glue G)))))) := by
          refine s1.trans ?_; gcongr; refine s2.trans ?_; gcongr; refine s3.trans ?_; gcongr
      _ = ((B2 * (K * (B4 * (N * B5))) : ℝ≥0) : ℝ≥0∞) * phi p q (dist' ν (glue G)) := by
          push_cast; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have s1 : phi p q (dist' Measure.count (inc a)) ≤ B1 * phi p q (dist' Measure.count a) :=
      hB1 _ _ _ fun n => by rw [hinc, norm_smul, mul_comm]
    have s2 := (hK (inc a)).2
    have s3 : ∀ i, phi p q (dist' ν (G i)) ≤ B6 * phi p q (dist' ν (T (inc a))) := fun i =>
      hB6 _ _ _ fun t => hC1 _ i
    have s4 : phi p q (dist' ν (glue G)) ≤ B3 * ∑ i, phi p q (dist' ν (G i)) :=
      hB3 _ _ (fun i => dist_meas ν (G i)) (glue_le hN G (hcm (inc a)))
    have s5 : ∑ i, phi p q (dist' ν (G i)) ≤ N * (B6 * phi p q (dist' ν (T (inc a)))) := by
      refine (Finset.sum_le_sum fun i _ => s3 i).trans (le_of_eq (by simp))
    calc _ ≤ (B3 : ℝ≥0∞) * (N * (B6 * (K * (B1 * phi p q (dist' Measure.count a))))) := by
          refine s4.trans ?_; gcongr; refine s5.trans ?_; gcongr; refine s2.trans ?_; gcongr
      _ = ((B3 * (N * (B6 * (K * B1))) : ℝ≥0) : ℝ≥0∞) * phi p q (dist' Measure.count a) := by
          push_cast; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

lemma from_scalar (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (h : Embeds ℝ p q) : Embeds X p q := by
  rw [embeds_iff _ p q hp hq] at h ⊢
  obtain ⟨T, hT, K, hK⟩ := h
  set N := Module.finrank ℝ X
  let b := Module.finBasis ℝ X
  obtain ⟨C, hC, hC1, hC2⟩ := coord_bounds b
  let co : Fin N → (ℕ →₀ X) →ₗ[ℝ] (ℕ →₀ ℝ) := fun i =>
    Finsupp.mapRange.linearMap ((LinearMap.proj i).comp b.equivFun.toLinearMap)
  have hco : ∀ i u n, co i u n = b.repr (u n) i := fun i u n => by simp [co]
  let S : (ℕ →₀ X) →ₗ[ℝ] (ℝ → X) :=
    { toFun := fun u t => ∑ i, T (co i u) t • b i
      map_add' := fun u v => by
        funext t; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        funext t; simp [mul_smul, Finset.smul_sum] }
  have hS : ∀ u t i, b.repr (S u t) i = T (co i u) t := by
    intro u t i
    change b.repr (∑ i, T (co i u) t • b i) i = _
    rw [b.repr_sum_self]
  obtain ⟨B4, hB4⟩ := phi_le (ι := Fin N) p q hp hq 1 hC
  obtain ⟨B6, hB6⟩ := phi_one p q hp hq hC
  refine ⟨S, fun u => ?_, B4 * (N * (K * B6)), fun u => ⟨?_, ?_⟩⟩
  · change StronglyMeasurable fun t => ∑ i, T (co i u) t • b i
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ => (hT (co i u)).smul_const (b i)
  all_goals set ν := volume.restrict (Set.Ioo (0 : ℝ) 1)
  · have s1 : phi p q (dist' Measure.count u) ≤
        B4 * ∑ i, phi p q (dist' Measure.count (co i u)) :=
      hB4 _ _ (fun i => dist_meas _ (co i u))
        (dist_dom _ u (fun i => co i u) hC fun n hn => by
          obtain ⟨i, hi⟩ := hC2 _ hn; exact ⟨i, by rw [hco]; exact hi⟩)
    have s2 : ∀ i, phi p q (dist' Measure.count (co i u)) ≤
        K * (B6 * phi p q (dist' ν (S u))) := fun i => by
      refine (hK (co i u)).1.trans ?_
      gcongr
      exact hB6 _ _ _ fun t => by rw [← hS]; exact hC1 _ i
    have s5 : ∑ i, phi p q (dist' Measure.count (co i u)) ≤
        N * (K * (B6 * phi p q (dist' ν (S u)))) := by
      refine (Finset.sum_le_sum fun i _ => s2 i).trans (le_of_eq (by simp))
    calc _ ≤ (B4 : ℝ≥0∞) * (N * (K * (B6 * phi p q (dist' ν (S u))))) := by
          refine s1.trans ?_; gcongr
      _ = _ := by push_cast; ring
  · have s1 : phi p q (dist' ν (S u)) ≤ B4 * ∑ i, phi p q (dist' ν (T (co i u))) :=
      hB4 _ _ (fun i => dist_meas _ _)
        (dist_dom _ (S u) (fun i => T (co i u)) hC fun t ht => by
          obtain ⟨i, hi⟩ := hC2 _ ht; exact ⟨i, by rw [← hS]; exact hi⟩)
    have s2 : ∀ i, phi p q (dist' ν (T (co i u))) ≤
        K * (B6 * phi p q (dist' Measure.count u)) := fun i => by
      refine (hK (co i u)).2.trans ?_
      gcongr
      exact hB6 _ _ _ fun n => by rw [hco]; exact hC1 _ i
    have s5 : ∑ i, phi p q (dist' ν (T (co i u))) ≤
        N * (K * (B6 * phi p q (dist' Measure.count u))) := by
      refine (Finset.sum_le_sum fun i _ => s2 i).trans (le_of_eq (by simp))
    calc _ ≤ (B4 : ℝ≥0∞) * (N * (K * (B6 * phi p q (dist' Measure.count u)))) := by
          refine s1.trans ?_; gcongr
      _ = _ := by push_cast; ring

end LorFin

open LorFin in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27153_c2.main := by
  intro p q hp hq X _ _ _ _
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  exact ⟨to_scalar p q hp0 hq0, from_scalar p q hp0 hq0⟩
