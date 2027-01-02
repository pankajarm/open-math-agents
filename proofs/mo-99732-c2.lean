import OMAStatements.S_mo_99732_c2
import Mathlib

namespace P_mo_99732_c2
open OMA.S_mo_99732_c2 MeasureTheory Set

theorem closedSq_eq : closedSq = Icc ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) := by
  rw [closedSq, Icc_prod_eq]

theorem sq_closure : closedSq ⊆ closure openSq := by
  rw [openSq, closure_prod_eq, closure_Ioo (zero_ne_one' ℝ)]; exact subset_rfl

theorem openSq_sub : openSq ⊆ closedSq := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem grad {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsq : closedSq ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hh : ∀ p ∈ openSq, dx (dx f) p + dy (dy f) p = 0)
    (h1 : ∀ᵐ y : ℝ, y ∈ Icc (0 : ℝ) 1 → dx f (0, y) = 0 ∧ dx f (1, y) = 0)
    (h2 : ∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → dy f (x, 0) = 0 ∧ dy f (x, 1) = 0) :
    ∀ p ∈ closedSq, fderiv ℝ f p = 0 := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hX : ContDiffOn ℝ 1 (dx f) U := hD.clm_apply contDiffOn_const
  have hY : ContDiffOn ℝ 1 (dy f) U := hD.clm_apply contDiffOn_const
  have hXX : ContinuousOn (dx (dx f)) U :=
    (hX.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hYY : ContinuousOn (dy (dy f)) U :=
    (hY.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hL : EqOn (fun p => dx (dx f) p + dy (dy f) p) (fun _ => 0) closedSq :=
    EqOn.of_subset_closure (s := openSq) hh ((hXX.add hYY).mono hsq) continuousOn_const
      openSq_sub sq_closure
  have df : ∀ p ∈ U, HasFDerivAt f (fderiv ℝ f p) p := fun p hp =>
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have dX : ∀ p ∈ U, HasFDerivAt (dx f) (fderiv ℝ (dx f) p) p := fun p hp =>
    ((hX.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have dY : ∀ p ∈ U, HasFDerivAt (dy f) (fderiv ℝ (dy f) p) p := fun p hp =>
    ((hY.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  let E : ℝ × ℝ → ℝ := fun p => dx f p ^ 2 + dy f p ^ 2
  have hEc : ContinuousOn E closedSq :=
    ((hX.continuousOn.pow 2).add (hY.continuousOn.pow 2)).mono hsq
  have hint : ∀ p ∈ closedSq, (f p • fderiv ℝ (dx f) p + dx f p • fderiv ℝ f p) (1, 0) +
      (f p • fderiv ℝ (dy f) p + dy f p • fderiv ℝ f p) (0, 1) = E p := by
    intro p hp
    have e : dx (dx f) p + dy (dy f) p = 0 := hL hp
    change f p * dx (dx f) p + dx f p * dx f p + (f p * dy (dy f) p + dy f p * dy f p) =
      dx f p ^ 2 + dy f p ^ 2
    linear_combination f p * e
  have hm : MeasurableSet closedSq := measurableSet_Icc.prod measurableSet_Icc
  have hcomp : IsCompact closedSq := isCompact_Icc.prod isCompact_Icc
  have hEi : IntegrableOn E closedSq := hEc.integrableOn_compact hcomp
  have key := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le
    (fun p => f p * dx f p) (fun p => f p * dy f p)
    (fun p => f p • fderiv ℝ (dx f) p + dx f p • fderiv ℝ f p)
    (fun p => f p • fderiv ℝ (dy f) p + dy f p • fderiv ℝ f p)
    ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) ⟨zero_le_one, zero_le_one⟩ ∅ countable_empty
    (by rw [← closedSq_eq]; exact (hf.continuousOn.mul hX.continuousOn).mono hsq)
    (by rw [← closedSq_eq]; exact (hf.continuousOn.mul hY.continuousOn).mono hsq)
    (fun p hp => (df p (hsq (openSq_sub hp.1))).mul (dX p (hsq (openSq_sub hp.1))))
    (fun p hp => (df p (hsq (openSq_sub hp.1))).mul (dY p (hsq (openSq_sub hp.1))))
    (by rw [← closedSq_eq]; exact hEi.congr_fun (fun p hp => (hint p hp).symm) hm)
  rw [← closedSq_eq, setIntegral_congr_fun hm hint] at key
  have z : ∀ g : ℝ → ℝ, (∀ᵐ x : ℝ, x ∈ Icc (0 : ℝ) 1 → g x = 0) → ∫ x in (0 : ℝ)..1, g x = 0 := by
    intro g hg
    apply intervalIntegral.integral_zero_ae
    filter_upwards [hg] with x hx hm
    rw [uIoc_of_le zero_le_one] at hm
    exact hx (Ioc_subset_Icc_self hm)
  have z1 := z (fun x => f (x, 1) * dy f (x, 1)) (h2.mono fun x h hx => by simp [(h hx).2])
  have z2 := z (fun x => f (x, 0) * dy f (x, 0)) (h2.mono fun x h hx => by simp [(h hx).1])
  have z3 := z (fun y => f (1, y) * dx f (1, y)) (h1.mono fun x h hx => by simp [(h hx).2])
  have z4 := z (fun y => f (0, y) * dx f (0, y)) (h1.mono fun x h hx => by simp [(h hx).1])
  have hz : ∫ p in closedSq, E p = 0 := by
    rw [key]
    simp only [z1, z2, z3, z4]
    norm_num
  have hae : E =ᵐ[volume.restrict closedSq] fun _ => 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => by positivity) hEi).mp hz
  have hE0 : EqOn E (fun _ => 0) closedSq :=
    Measure.eqOn_of_ae_eq hae hEc continuousOn_const
      (sq_closure.trans (closure_mono (interior_maximal openSq_sub (isOpen_Ioo.prod isOpen_Ioo))))
  intro p hp
  have e : dx f p ^ 2 + dy f p ^ 2 = 0 := hE0 hp
  have e1 : fderiv ℝ f p (1, 0) = 0 := (by nlinarith [sq_nonneg (dx f p), sq_nonneg (dy f p)] : dx f p = 0)
  have e2 : fderiv ℝ f p (0, 1) = 0 := (by nlinarith [sq_nonneg (dx f p), sq_nonneg (dy f p)] : dy f p = 0)
  ext
  · simpa using e1
  · simpa using e2

theorem const {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsq : closedSq ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ∀ p ∈ closedSq, fderiv ℝ f p = 0) :
    ∀ p ∈ closedSq, ∀ q ∈ closedSq, f p = f q := by
  intro p hp q hq
  have hc : Convex ℝ closedSq := (convex_Icc 0 1).prod (convex_Icc 0 1)
  have := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := f) (f' := fun _ => 0) (C := 0)
    (fun x hx => by
      have := ((hf.contDiffAt (hU.mem_nhds (hsq hx))).differentiableAt (by norm_num)).hasFDerivAt
      rw [hg x hx] at this
      exact this.hasFDerivWithinAt) (fun x _ => by simp) hq hp
  rw [zero_mul] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end P_mo_99732_c2

theorem OMA.solution : type_of% @OMA.S_mo_99732_c2.main := by
  intro f U hU hsq hf hh h1 h2
  have hg := P_mo_99732_c2.grad hU hsq hf hh h1 h2
  have hc := P_mo_99732_c2.const hU hsq hf hg
  exact ⟨hg, hc, fun Ω X hX s t ω => hc _ (hX t ω) _ (hX s ω)⟩
