import OMAStatements.S_mo_445269
import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
import Mathlib.Analysis.BoxIntegral.Integrability

open BoxIntegral MeasureTheory Filter Set

namespace W47_445269

noncomputable def unitBox (m : ℕ) : BoxIntegral.Box (Fin m) where
  lower := 0
  upper := 1
  lower_lt_upper := fun _ => zero_lt_one

lemma unitBox_Icc (m : ℕ) :
    Box.Icc (unitBox m) = Set.pi Set.univ (fun _ : Fin m => Set.Icc (0:ℝ) 1) := by
  rw [Box.Icc_def, Set.pi_univ_Icc]
  rfl

lemma unitBox_vol (m : ℕ) : ∏ j, ((unitBox m).upper j - (unitBox m).lower j) = 1 := by
  simp [unitBox]

lemma hasIntegral_congr_Icc {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Box ι} {l : IntegrationParams} {g h : (ι → ℝ) → E} {y : E}
    (hgh : ∀ x ∈ Box.Icc I, g x = h x)
    (H : HasIntegral I l g BoxAdditiveMap.volume y) :
    HasIntegral I l h BoxAdditiveMap.volume y := by
  unfold HasIntegral at H ⊢
  refine H.congr (fun π => ?_)
  unfold integralSum
  exact Finset.sum_congr rfl fun J _ => by rw [hgh _ (π.tag_mem_Icc J)]

lemma hasIntegral_mem_convex {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Box ι} {l : IntegrationParams} {g : (ι → ℝ) → E} {y : E} {C : Set E}
    (hC : Convex ℝ C) (hCc : IsClosed C)
    (hI : ∏ j, (I.upper j - I.lower j) = 1)
    (hg : ∀ x ∈ Box.Icc I, g x ∈ C)
    (H : HasIntegral I l g BoxAdditiveMap.volume y) : y ∈ C := by
  refine hCc.mem_of_tendsto H ?_
  rw [← IntegrationParams.toFilter_inf_iUnion_eq]
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with π hπ
  have hπ' : π.IsPartition := by
    rw [TaggedPrepartition.isPartition_iff_iUnion_eq]
    simpa using hπ
  unfold integralSum
  simp only [BoxAdditiveMap.volume_apply]
  refine hC.sum_mem (fun J _ => ?_) ?_ (fun J _ => hg _ (π.tag_mem_Icc J))
  · exact Finset.prod_nonneg fun j _ => sub_nonneg.2 (J.lower_le_upper j)
  · have := (volume : Measure (ι → ℝ)).toBoxAdditive.sum_partition_boxes le_top hπ'
    simp only [Box.volume_apply] at this
    rw [← hI]
    exact this

end W47_445269

open W47_445269 in
theorem OMA.solution : type_of% @OMA.S_mo_445269.main := by
  intro n E _ _ _ f Df S C Δ hC hCc hCne hS hfc hDf hdiv hjump
  classical
  obtain ⟨c, hc⟩ := hCne
  set I := unitBox (n + 1) with hIdef
  have hIcc : Box.Icc I = Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0:ℝ) 1) :=
    unitBox_Icc _
  have Hc : ContinuousOn f (Box.Icc I) := by rw [hIcc]; exact hfc
  let L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → E) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight
      (Pi.single 0 c)
  let f' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → E) :=
    fun x => if x ∈ S then L else Df x
  have hL : ∑ i, L (Pi.single i 1) i = c := by
    simp [L, ContinuousLinearMap.smulRight_apply, Pi.single_apply]
  have H := BoxIntegral.hasIntegral_GP_divergence_of_forall_hasDerivWithinAt I f f'
    (S ∩ Box.Icc I) (hS.mono inter_subset_left) (fun x hx => Hc x hx.2) (by
      intro x hx
      have hxS : x ∉ S := fun h => hx.2 ⟨h, hx.1⟩
      have : f' x = Df x := if_neg hxS
      rw [this]
      have h1 := hDf x ⟨hIcc ▸ hx.1, hxS⟩
      rw [hIcc]
      exact h1)
  have hface : ∀ i : Fin (n + 1),
      (integral (I.face i) IntegrationParams.GP (fun x => f (i.insertNth (I.upper i) x) i)
          BoxAdditiveMap.volume -
        integral (I.face i) IntegrationParams.GP (fun x => f (i.insertNth (I.lower i) x) i)
          BoxAdditiveMap.volume) = Δ i := by
    intro i
    have hup : I.upper i ∈ Set.Icc (I.lower i) (I.upper i) := ⟨I.lower_le_upper i, le_rfl⟩
    have hlo : I.lower i ∈ Set.Icc (I.lower i) (I.upper i) := ⟨le_rfl, I.lower_le_upper i⟩
    have c1 : ContinuousOn (fun x => f (i.insertNth (I.upper i) x) i) (Box.Icc (I.face i)) :=
      (continuous_apply i).comp_continuousOn (Box.continuousOn_face_Icc Hc hup)
    have c0 : ContinuousOn (fun x => f (i.insertNth (I.lower i) x) i) (Box.Icc (I.face i)) :=
      (continuous_apply i).comp_continuousOn (Box.continuousOn_face_Icc Hc hlo)
    have i1 := integrable_of_continuousOn IntegrationParams.GP c1 volume
    have i0 := integrable_of_continuousOn IntegrationParams.GP c0 volume
    have Hs := i1.hasIntegral.sub i0.hasIntegral
    have Hs' : HasIntegral (I.face i) IntegrationParams.GP (fun _ => Δ i) BoxAdditiveMap.volume
        (integral (I.face i) IntegrationParams.GP (fun x => f (i.insertNth (I.upper i) x) i)
          BoxAdditiveMap.volume -
        integral (I.face i) IntegrationParams.GP (fun x => f (i.insertNth (I.lower i) x) i)
          BoxAdditiveMap.volume) := by
      refine hasIntegral_congr_Icc (fun x hx => ?_) Hs
      have hy : i.insertNth (I.lower i) x ∈ Box.Icc I := I.mapsTo_insertNth_face_Icc hlo hx
      rw [hIcc] at hy
      have := hjump i _ hy
      simp only [Fin.update_insertNth] at this
      exact this
    have Hc' := hasIntegral_const (I := I.face i) (l := IntegrationParams.GP)
      (vol := (BoxAdditiveMap.volume : Fin n →ᵇᵃ E →L[ℝ] E)) (Δ i)
    rw [Hs'.unique Hc', BoxAdditiveMap.volume_apply]
    simp [hIdef, unitBox]
  simp only [hface] at H
  refine hasIntegral_mem_convex hC hCc (unitBox_vol _) (fun x hx => ?_) H
  by_cases hxS : x ∈ S
  · have : f' x = L := if_pos hxS
    rw [this, hL]
    exact hc
  · have : f' x = Df x := if_neg hxS
    rw [this]
    have := hdiv x ⟨hIcc ▸ hx, hxS⟩
    simpa [Pi.basisFun_apply] using this
