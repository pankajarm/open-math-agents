import OMAStatements.S_mo_440960_c2
import Mathlib

namespace P440960
open MeasureTheory ProbabilityTheory OMA.S_mo_440960_c2 Set

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y]

/-- the tautological kernel -/
noncomputable def M (X : Type) [MeasurableSpace X] : Kernel (ProbabilityMeasure X) X :=
  ⟨fun P => (P : Measure X), measurable_subtype_coe⟩

instance : IsMarkovKernel (M X) := ⟨fun P => P.2⟩

/-- joint law of `(f x, x)` -/
noncomputable def J (f : X → Y) : Kernel (ProbabilityMeasure X) (Y × X) := (M X).map fun x => (f x, x)

variable {f : X → Y}

lemma J_markov (hf : Measurable f) : IsMarkovKernel (J f) :=
  Kernel.IsMarkovKernel.map _ (hf.prodMk measurable_id')

lemma J_apply (hf : Measurable f) (P : ProbabilityMeasure X) {t : Set Y} {B : Set X} (ht : MeasurableSet t)
    (hB : MeasurableSet B) : J f P (t ×ˢ B) = (P : Measure X) (f ⁻¹' t ∩ B) := by
  rw [J, Kernel.map_apply' _ (hf.prodMk measurable_id') _ (ht.prod hB)]; rfl

lemma J_fst (hf : Measurable f) (P : ProbabilityMeasure X) : (J f).fst P = (P : Measure X).map f := by
  ext t ht
  rw [Kernel.fst_apply' _ _ ht, Measure.map_apply hf ht, J,
    Kernel.map_apply' _ (hf.prodMk measurable_id') _ (show MeasurableSet {p : Y × X | p.1 ∈ t} from measurable_fst ht)]; rfl

lemma exists_E (hf : Measurable f) : ∃ E : ProbabilityMeasure X → ProbabilityMeasure (X × X),
    IsCondOp (MeasurableSpace.comap f ‹MeasurableSpace Y›) E ∧ Measurable E := by
  haveI := J_markov (X := X) hf
  let K := (J f).condKernel
  let D : Kernel (ProbabilityMeasure X × X) X := K.comap (Prod.map id f) (measurable_id.prodMap hf)
  let E : Kernel (ProbabilityMeasure X) (X × X) := (M X) ⊗ₖ D
  refine ⟨fun P => ⟨E P, inferInstance⟩, ?_, Measurable.subtype_mk E.measurable⟩
  intro P A B hA hB
  have hm : MeasurableSpace.comap f ‹MeasurableSpace Y› ≤ ‹MeasurableSpace X› := hf.comap_le
  have hg : Measurable fun y => K (P, y) B := (K.measurable_coe hB).comp measurable_prodMk_left
  have hgf : Measurable fun x => K (P, f x) B := hg.comp hf
  have hle : ∀ y, K (P, y) B ≤ 1 := fun y => prob_le_one
  have hint : Integrable (fun x => (K (P, f x) B).toReal) (P : Measure X) := by
    refine Integrable.of_bound (C := 1) hgf.ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle (f x))
  have key : (fun x => (K (P, f x) B).toReal) =ᵐ[(P : Measure X)]
      (P : Measure X)[B.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap f ‹MeasurableSpace Y›] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const _).indicator hB)
      (fun s _ _ => hint.integrableOn) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩ _
      rw [integral_toReal hgf.aemeasurable (ae_of_all _ fun x => (hle _).trans_lt ENNReal.one_lt_top),
        ← setLIntegral_map (μ := (P : Measure X)) ht hg hf, ← J_fst hf,
        _root_.ProbabilityTheory.setLIntegral_condKernel_eq_measure_prod _ ht hB, J_apply hf P ht hB,
        integral_indicator hB, Measure.restrict_restrict hB, inter_comm]
      simp [Measure.real]
    · exact ((hg.comp (comap_measurable f)).ennreal_toReal).stronglyMeasurable.aestronglyMeasurable
  change (E P).real (A ×ˢ B) = _
  rw [rect, ← setIntegral_congr_ae hA (key.mono fun x hx _ => hx),
    integral_toReal hgf.aemeasurable (ae_of_all _ fun x => (hle _).trans_lt ENNReal.one_lt_top),
    Measure.real, Kernel.compProd_apply_prod hA hB]
  rfl

lemma uniq {X : Type} {G : MeasurableSpace X} [MeasurableSpace X] {E E' : ProbabilityMeasure X → ProbabilityMeasure (X × X)}
    (h : IsCondOp G E) (h' : IsCondOp G E') : E' = E := by
  funext P
  apply Subtype.ext
  haveI : IsProbabilityMeasure (E' P : Measure (X × X)) := (E' P).2
  haveI : IsProbabilityMeasure (E P : Measure (X × X)) := (E P).2
  change (E' P : Measure (X × X)) = (E P : Measure (X × X))
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ (by simp)
  rintro _ ⟨A, hA, B, hB, rfl⟩
  have := (h' P A B hA hB).trans (h P A B hA hB).symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this

end P440960

open P440960 OMA.S_mo_440960_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_440960_c2.main := by
  intro X G m₀ _ _ hG hc
  have h := @exists_E X X m₀ _ _ G hc id (fun s hs => hG s hs)
  rw [MeasurableSpace.comap_id] at h
  obtain ⟨E, h1, h2⟩ := h
  exact ⟨E, h1, h2, fun E' h' => uniq h1 h'⟩
