import OMAStatements.S_mo_339034
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_339034.main := by
  intro n d b hb
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      MeasurableSet (OMA.S_mo_339034.anchoredBox b i) := by
    intro i _
    exact MeasurableSet.univ_pi (fun j => measurableSet_Icc)
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      volume (OMA.S_mo_339034.anchoredBox b i) ≠ ⊤ := by
    intro i _
    unfold OMA.S_mo_339034.anchoredBox
    rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun j _ => ENNReal.ofReal_ne_top)
  have key := measureReal_biUnion_eq_sum_powerset (μ := volume) hmeas hfin
  have hU : (⋃ i : Fin n, OMA.S_mo_339034.anchoredBox b i)
      = ⋃ i ∈ (Finset.univ : Finset (Fin n)), OMA.S_mo_339034.anchoredBox b i := by
    simp
  rw [hU, ← measureReal_def, key]
  refine Finset.sum_congr ?_ ?_
  · ext u
    simp [Finset.nonempty_iff_ne_empty]
  · intro u hu
    have hne : u.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact (Finset.mem_erase.1 hu).1
    congr 1
    have hI : (⋂ i ∈ u, OMA.S_mo_339034.anchoredBox b i)
        = Set.Icc (0 : Fin d → ℝ) (fun j => u.inf' hne (fun i => b i j)) := by
      ext x
      simp only [OMA.S_mo_339034.anchoredBox, Set.mem_iInter, Set.mem_pi, Set.mem_univ,
        true_implies, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Finset.le_inf'_iff]
      constructor
      · intro h
        refine ⟨fun j => ?_, fun j => ?_⟩
        · obtain ⟨i, hi⟩ := hne
          exact (h i hi j).1
        · intro i hi
          exact (h i hi j).2
      · intro h i hi j
        exact ⟨h.1 j, h.2 j i hi⟩
    rw [hI, measureReal_def, Real.volume_Icc_pi_toReal]
    · refine Finset.prod_congr rfl ?_
      intro j _
      rw [OMA.S_mo_339034.boxInf, dif_pos hne]
      simp
    · intro j
      simp only [Pi.zero_apply]
      exact Finset.le_inf' hne _ (fun i _ => hb i j)
