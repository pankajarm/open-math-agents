import OMAStatements.S_mo_476361
import Mathlib

namespace OMA.W204

open MeasureTheory Filter Topology

lemma bidual_surj (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Φ : StrongDual ℝ (StrongDual ℝ E)) : ∃ x, NormedSpace.inclusionInDoubleDual ℝ E x = Φ := by
  let T := InnerProductSpace.toDual ℝ E
  let ψ : StrongDual ℝ E :=
    { toFun := fun y => Φ (T y)
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun r a => by simp [map_smul]
      cont := Φ.continuous.comp T.continuous }
  refine ⟨T.symm ψ, ?_⟩
  ext ℓ
  obtain ⟨y, rfl⟩ := T.surjective ℓ
  rw [NormedSpace.dual_def]
  change T y (T.symm ψ) = Φ (T y)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, ← InnerProductSpace.toDual_apply_apply]
  change T (T.symm ψ) y = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma closedS {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (p : ℕ) (Y : Set (EuclideanSpace ℝ (Fin p))) (hY : IsClosed Y) :
    IsClosed {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  apply isClosed_of_closure_subset
  intro f hf
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hf
  have hm := tendstoInMeasure_of_tendsto_Lp hlim
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n, u (ns n) x ∈ Y := ae_all_iff.mpr (fun n => hu (ns n))
  show ∀ᵐ x ∂μ, f x ∈ Y
  filter_upwards [hall, hns] with x hx hl
  exact hY.mem_of_tendsto hl (Eventually.of_forall hx)

lemma convexS {X : Type} [MeasurableSpace X] (μ : Measure X)
    (p : ℕ) (Y : Set (EuclideanSpace ℝ (Fin p))) (hY : Convex ℝ Y) :
    Convex ℝ {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  intro f hf g hg a b ha hb hab
  show ∀ᵐ x ∂μ, (a • f + b • g) x ∈ Y
  filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
    with x hfx hgx h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply]
  exact hY hfx hgx ha hb hab

lemma boundedS {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (p : ℕ) (Y : Set (EuclideanSpace ℝ (Fin p))) (hY : IsCompact Y) :
    Bornology.IsBounded {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y} := by
  obtain ⟨R, hR⟩ := hY.isBounded.subset_closedBall 0
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨measureUnivNNReal μ ^ (ENNReal.toReal 2)⁻¹ * max R 0, fun f hf => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Lp.norm_le_of_ae_bound (le_max_right _ _)
  filter_upwards [(hf : ∀ᵐ x ∂μ, f x ∈ Y)] with x hx
  have := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at this
  exact this.trans (le_max_left _ _)

end OMA.W204

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hYc hYv
  set E := Lp (EuclideanSpace ℝ (Fin p)) 2 μ
  set S := {f : E | ∀ᵐ x ∂μ, f x ∈ Y}
  have hcl : closure (toWeakSpace ℝ E '' S) = toWeakSpace ℝ E '' S := by
    rw [← (OMA.W204.convexS μ p Y hYv).toWeakSpace_closure ℝ,
      (OMA.W204.closedS μ p Y hYc.isClosed).closure_eq]
  rw [← hcl]
  apply NormedSpace.isCompact_closure_of_isBounded
  · rw [Set.preimage_image_eq S (toWeakSpace ℝ E).injective]
    exact OMA.W204.boundedS μ p Y hYc
  · intro z _
    obtain ⟨x, hx⟩ := OMA.W204.bidual_surj E (StrongDual.toWeakDual.symm z)
    exact ⟨toWeakSpace ℝ E x, by
      rw [NormedSpace.inclusionInDoubleDualWeak_apply]
      rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]⟩
