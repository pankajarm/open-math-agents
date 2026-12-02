import OMAStatements.S_mo_476235
import Mathlib

namespace OMA.W237

open scoped InnerProductSpace
open Filter Topology

theorem key {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type} (l : Filter ι) (P : ι → H →L[ℂ] H) (C : ℝ) (hP : ∀ i, ‖P i‖ ≤ C)
    (hconv : ∀ v, Tendsto (fun i => P i v) l (𝓝 v)) (x y : ℕ → H)
    (hs : Summable fun k => ‖x k‖ * ‖y k‖) :
    Tendsto (fun i => ∑' k, ⟪y k, P i (x k)⟫_ℂ) l (𝓝 (∑' k, ⟪y k, x k⟫_ℂ)) := by
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => C * (‖x k‖ * ‖y k‖))
    (hs.mul_left C) (fun k => tendsto_const_nhds.inner (hconv (x k))) ?_
  refine Eventually.of_forall (fun i k => ?_)
  calc ‖⟪y k, P i (x k)⟫_ℂ‖ ≤ ‖y k‖ * ‖P i (x k)‖ := norm_inner_le_norm _ _
    _ ≤ ‖y k‖ * (C * ‖x k‖) := by
        gcongr
        exact ((P i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hP i) (norm_nonneg _))
    _ = C * (‖x k‖ * ‖y k‖) := by ring

theorem fin_id {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {β : Type} {L : SummationFilter β} (b : GeneralSchauderBasis β ℂ H L)
    (T : H →L[ℂ] H) (x y : ℕ → H)
    (hT : ∀ v : H, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v)) (A : Finset β) :
    HasSum (fun k => ⟪y k, GeneralSchauderBasis.proj b A (x k)⟫_ℂ)
      (∑ n ∈ A, b.coord n (T (b n))) := by
  have h : ∀ n, HasSum (fun k => b.coord n (⟪y k, b n⟫_ℂ • x k)) (b.coord n (T (b n))) :=
    fun n => (hT (b n)).mapL (b.coord n)
  have := hasSum_sum (s := A) (fun n _ => h n)
  convert this using 1
  funext k
  rw [GeneralSchauderBasis.proj_apply, inner_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [inner_smul_right, map_smul, smul_eq_mul, mul_comm]

end OMA.W237

open scoped InnerProductSpace in
open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_476235.main := by
  intro H _ _ _ e T hTr
  obtain ⟨x, y, hs, hT⟩ := hTr
  have hb : ∀ b : UnconditionalSchauderBasis ℕ ℂ H,
      HasSum (fun n : ℕ => b.coord n (T (b n))) (∑' k, ⟪y k, x k⟫_ℂ) := by
    intro b
    obtain ⟨C, hC⟩ := UnconditionalSchauderBasis.exists_norm_proj_le b
    have hk := OMA.W237.key (SummationFilter.unconditional ℕ).filter
      (fun A => GeneralSchauderBasis.proj b A) C hC
      (fun v => GeneralSchauderBasis.tendsto_proj b v) x y hs
    unfold HasSum
    refine hk.congr (fun A => ?_)
    exact (OMA.W237.fin_id b T x y hT A).tsum_eq
  have htr : OMA.S_mo_476235.hilbertTrace e T = ∑' k, ⟪y k, x k⟫_ℂ := by
    have := hb e.toUnconditionalSchauderBasis
    unfold OMA.S_mo_476235.hilbertTrace
    refine (HasSum.tsum_eq ?_)
    convert this using 1
    funext n
    rfl
  rw [htr]
  refine ⟨fun b => ?_, hb⟩
  obtain ⟨C, hC⟩ := SchauderBasis.exists_norm_proj_le b
  have hk := OMA.W237.key atTop (fun n => SchauderBasis.proj b n) C hC
    (fun v => SchauderBasis.tendsto_proj b v) x y hs
  refine hk.congr (fun N => ?_)
  exact (OMA.W237.fin_id b T x y hT (Finset.range N)).tsum_eq
