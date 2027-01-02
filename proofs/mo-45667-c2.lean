import OMAStatements.S_mo_45667_c2
open MeasureTheory OMA.S_mo_45667_c2

theorem OMA.solution : type_of% @OMA.S_mo_45667_c2.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ _ ρ μ _ _ hρ
  constructor
  · intro a b c
    simp [gal, mul_assoc, add_assoc, add_smul, smul_add, map_add, map_smul]
    abel
  rintro ⟨⟨⟨R,t⟩,v⟩,x⟩
  have hR : MeasurePreserving (· * R) μ μ := by
    haveI : IsProbabilityMeasure (μ.map (· * R)) :=
      ⟨by rw [Measure.map_apply (measurable_mul_const R) MeasurableSet.univ]
          simp⟩
    exact ⟨measurable_mul_const R, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  constructor
  · have h := ((measurePreserving_mul_left μ R).prod
        (measurePreserving_add_left (volume : Measure ℝ) t)).prod
        ((ρ R).measurePreserving.add_left volume v)
    exact h.skew_product (g := fun y z => x + (y.1.2 • v + ρ R z))
      (by apply Continuous.measurable
          unfold Function.uncurry
          fun_prop)
      (Filter.Eventually.of_forall (fun y =>
        (((ρ R).measurePreserving.add_left volume (y.1.2 • v)).add_left volume x).map_eq))
  · have h := (hR.prod (measurePreserving_add_right (volume : Measure ℝ) t)).skew_product
      (μc := (volume : Measure V)) (μd := volume)
      (g := fun y w => w + ρ y.1 v)
      (measurable_snd.add ((hρ v).measurable.comp measurable_fst.fst))
      (Filter.Eventually.of_forall fun y =>
        (measurePreserving_add_right (volume : Measure V) (ρ y.1 v)).map_eq)
    exact h.skew_product (g := fun y z => z + (t • y.2 + ρ y.1.1 x))
      (measurable_snd.add ((measurable_const.smul measurable_fst.snd).add
        ((hρ x).measurable.comp measurable_fst.fst.fst)))
      (Filter.Eventually.of_forall fun y =>
        (measurePreserving_add_right (volume : Measure V) (t • y.2 + ρ y.1.1 x)).map_eq)
