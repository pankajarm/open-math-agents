import OMAStatements.S_mo_352928
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_352928.main := by
  intro ι f
  constructor
  · rintro ⟨s, hs, hne, hinv⟩
    set S := hs.toFinset with hS
    have hSne : S.Nonempty := by simpa [hS] using hne
    have hc0 : (S.card : ENNReal) ≠ 0 := by simpa using hSne.card_pos.ne'
    have hct : (S.card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    let μ : Measure (AddCircle (1 : ℝ)) := (S.card : ENNReal)⁻¹ • ∑ y ∈ S, Measure.dirac y
    have key : ∀ (g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)), Measurable g →
        ∀ T : Finset (AddCircle (1 : ℝ)),
        Measure.map g (∑ y ∈ T, Measure.dirac y) = ∑ y ∈ T, Measure.dirac (g y) := by
      intro g hg T
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.map_add _ _ hg, ih,
          Measure.map_dirac' hg]
    refine ⟨μ, ⟨?_⟩, ?_, ?_⟩
    · simp only [μ, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one,
        smul_eq_mul]
      exact ENNReal.inv_mul_cancel hc0 hct
    · intro i
      have hm : Measurable (f i) := (f i).continuous.measurable
      simp only [μ]
      rw [Measure.map_smul, key _ hm]
      congr 1
      classical
      have himg : S.image (f i) = S := by
        apply Finset.coe_injective
        simp [hS, hinv i]
      conv_rhs => rw [← himg]
      rw [Finset.sum_image (fun a _ b _ h => (f i).injective h)]
    · obtain ⟨x, hx⟩ := hne
      refine ⟨x, ?_⟩
      have hxS : x ∈ S := by simpa [hS] using hx
      simp only [μ, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hct) ?_
      refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun y => Measure.dirac y {x})
        (fun _ _ => zero_le) hxS))
      simp
  · rintro ⟨μ, hμ, hinv, x, hx⟩
    have hpt : ∀ i y, μ {f i y} = μ {y} := by
      intro i y
      have h := congrArg (fun ν => ν {f i y}) (hinv i)
      have e : Measure.map (f i) μ = Measure.map ((f i).toMeasurableEquiv) μ := rfl
      rw [e, MeasurableEquiv.map_apply] at h
      rw [← h]
      congr 1
      ext z
      simp [(f i).injective.eq_iff]
    set s := {y | μ {x} ≤ μ {y}} with hsdef
    have hfin : s.Finite := by
      have := Measure.finite_const_le_meas_of_disjoint_iUnion μ hx
        (As := fun y : AddCircle (1 : ℝ) => ({y} : Set _)) (fun _ => MeasurableSet.singleton _)
        (fun a b hab => Set.disjoint_singleton.2 hab) (measure_ne_top μ _)
      exact this
    refine ⟨s, hfin, ⟨x, show μ {x} ≤ μ {x} from le_refl _⟩, fun i => ?_⟩
    have hsub : f i '' s ⊆ s := by
      rintro _ ⟨y, hy, rfl⟩
      show μ {x} ≤ μ {f i y}
      rw [hpt]; exact hy
    exact Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_image_of_injective _ (f i).injective]) hfin
