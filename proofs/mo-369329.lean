import OMAStatements.S_mo_369329
import Mathlib
-- Credit: @pankajarm
-- Decay estimates follow Mathlib Analysis/Fourier/PoissonSummation.lean
open Filter Asymptotics TopologicalSpace

namespace X198w2C

open OMA.S_mo_369329

theorem hnorm (φ : SchwartzMap ℝ ℂ) (K : Compacts ℝ) :
    Summable fun n : ℤ =>
      ‖((⟨φ, φ.continuous⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight (n : ℝ))).restrict K‖ :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((isBigO_norm_restrict_cocompact ⟨_, φ.continuous⟩ (zero_lt_one.trans one_lt_two)
      (φ.isBigO_cocompact_rpow (-2)) K).comp_tendsto Int.tendsto_coe_cofinite)

theorem summ_add (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    Summable (fun n : ℤ => ‖φ (x + (n : ℝ))‖) := by
  let K : Compacts ℝ := ⟨{x}, isCompact_singleton⟩
  refine (hnorm φ K).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  have hx : x ∈ (K : Set ℝ) := Set.mem_singleton x
  refine le_of_eq_of_le ?_ (ContinuousMap.norm_coe_le_norm _ ⟨x, hx⟩)
  rfl

theorem tsum_neg_eq (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    periodize φ x = ∑' n : ℤ, φ (x + (n : ℝ)) := by
  unfold periodize
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext n
  simp [sub_eq_add_neg]

end X198w2C

open X198w2C in
theorem OMA.solution : type_of% @OMA.S_mo_369329.main := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have := (Equiv.neg ℤ).summable_iff.mpr (summ_add φ x)
    convert this using 2 with n
    simp [sub_eq_add_neg]
  · intro x
    unfold OMA.S_mo_369329.periodize
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    congr 1
    funext n
    simp only [Equiv.coe_addRight]
    push_cast
    ring_nf
  · let f : C(ℝ, ℂ) := ⟨φ, φ.continuous⟩
    have hs := ContinuousMap.summable_of_locally_summable_norm (hnorm φ)
    have heq : OMA.S_mo_369329.periodize φ =
        ⇑(∑' n : ℤ, f.comp (ContinuousMap.addRight (n : ℝ))) := by
      funext x
      rw [tsum_neg_eq]
      exact ((ContinuousMap.hasSum_apply hs.hasSum x).tsum_eq)
    rw [heq]
    exact ContinuousMap.continuous _
