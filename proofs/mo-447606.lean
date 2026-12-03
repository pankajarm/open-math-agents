import OMAStatements.S_mo_447606
import Mathlib

namespace OMA.W299

/-- The real line with the discrete topology. -/
def D : Type := ℝ

instance : TopologicalSpace D := ⊥

instance : DiscreteTopology D := ⟨rfl⟩

instance : MeasurableSpace D := ⊤

instance : BorelSpace D := ⟨(borel_eq_top_of_discrete).symm⟩

instance : MeasurableSingletonClass D := ⟨fun _ => trivial⟩

def toR (x : D) : ℝ := x

theorem countReg : (MeasureTheory.Measure.count : MeasureTheory.Measure D).Regular := by
  haveI : MeasureTheory.IsFiniteMeasureOnCompacts
      (MeasureTheory.Measure.count : MeasureTheory.Measure D) := by
    refine ⟨fun K hK => ?_⟩
    have hf : K.Finite := hK.finite_of_discrete
    rw [MeasureTheory.Measure.count_apply_finite' hf (hK.isClosed.measurableSet)]
    exact ENNReal.coe_lt_top
  haveI : (MeasureTheory.Measure.count : MeasureTheory.Measure D).OuterRegular := by
    refine ⟨fun A _ r hr => ⟨A, subset_rfl, isOpen_discrete A, hr⟩⟩
  refine { innerRegular := ?_ }
  intro U _ r hr
  by_cases hU : U.Finite
  · exact ⟨U, subset_rfl, hU.isCompact, hr⟩
  · have hrt : r ≠ ⊤ := ne_top_of_lt hr
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hrt
    obtain ⟨t, htU, htc⟩ := Set.Infinite.exists_subset_card_eq hU n
    refine ⟨(t : Set D), htU, t.finite_toSet.isCompact, ?_⟩
    rw [MeasureTheory.Measure.count_apply_finset, htc]
    exact hn

end OMA.W299

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447606.main) := by
  intro h
  have hO := h OMA.W299.D ℝ Measure.count volume OMA.W299.countReg inferInstance
  set μ : Measure (OMA.W299.D × ℝ) := (Measure.count : Measure OMA.W299.D).prod volume
  set Δ : Set (OMA.W299.D × ℝ) := {z | OMA.W299.toR z.1 = z.2} with hΔ
  have hcont : Continuous (fun z : OMA.W299.D × ℝ => OMA.W299.toR z.1) :=
    (continuous_of_discreteTopology (f := OMA.W299.toR)).comp continuous_fst
  have hΔc : IsClosed Δ := isClosed_eq hcont continuous_snd
  have hΔ0 : μ Δ = 0 := by
    rw [Measure.prod_apply hΔc.measurableSet]
    have : ∀ x : OMA.W299.D, volume (Prod.mk x ⁻¹' Δ) = 0 := by
      intro x
      have : Prod.mk x ⁻¹' Δ = {OMA.W299.toR x} := by
        ext y; simp [hΔ, eq_comm]
      rw [this, Real.volume_singleton]
    simp [this]
  obtain ⟨U, hΔU, hUo, hU1⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) Δ 1 (by rw [hΔ0]; exact one_pos)
  have hpos : ∀ x : OMA.W299.D, volume (Prod.mk x ⁻¹' U) ≠ 0 := by
    intro x
    have ho : IsOpen (Prod.mk x ⁻¹' U) := hUo.preimage (Continuous.prodMk_right x)
    have hx : OMA.W299.toR x ∈ Prod.mk x ⁻¹' U := hΔU (show OMA.W299.toR x = OMA.W299.toR x from rfl)
    exact (ho.measure_pos volume ⟨_, hx⟩).ne'
  let f : OMA.W299.D → ENNReal := fun x => volume (Prod.mk x ⁻¹' U)
  let S : ℕ → Set OMA.W299.D := fun n => {x | ((n : ENNReal))⁻¹ ≤ f x}
  have hcov : (⋃ n, S n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hpos x)
    exact ⟨n, hn.le⟩
  obtain ⟨n, hn⟩ : ∃ n, (S n).Infinite := by
    by_contra hne
    simp only [not_exists, Set.not_infinite] at hne
    have : (Set.univ : Set ℝ).Countable := by
      have h2 : (⋃ n, S n).Countable := Set.countable_iUnion (fun n => (hne n).countable)
      rw [hcov] at h2
      exact h2
    exact Cardinal.not_countable_real this
  have hint : μ U = ∫⁻ x, f x ∂Measure.count := Measure.prod_apply hUo.measurableSet
  have hge : ((n : ENNReal))⁻¹ * Measure.count {x | ((n : ENNReal))⁻¹ ≤ f x} ≤
      ∫⁻ x, f x ∂Measure.count :=
    mul_meas_ge_le_lintegral (fun _ _ => MeasurableSpace.measurableSet_top) _
  rw [Measure.count_apply_infinite hn, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr
    (ENNReal.natCast_ne_top n)), top_le_iff, ← hint] at hge
  rw [hge] at hU1
  exact absurd hU1 (not_lt.mpr le_top)
