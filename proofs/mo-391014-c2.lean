import OMAStatements.S_mo_391014_c2
import Mathlib

namespace P4H
open OMA.S_mo_391014_c2

variable {n : ℕ} {X : Set (Fin n → ℂ)} {O : Set ((Fin n → ℂ) → ℂ)}

theorem bdd (hO : ∀ f ∈ O, ContinuousOn f X) {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKX : K ⊆ X)
    {f : (Fin n → ℂ) → ℂ} (hf : f ∈ O) : BddAbove ((fun w => ‖f w‖) '' K) :=
  (hK.image_of_continuousOn ((hO f hf).mono hKX).norm).bddAbove

theorem sub (hO : ∀ f ∈ O, ContinuousOn f X) {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKX : K ⊆ X) :
    K ⊆ hull O X K := fun z hz => ⟨hKX hz, fun f hf => le_csSup (bdd hO hK hKX hf) ⟨z, hz, rfl⟩⟩

theorem cpt (hX : IsClosed X) (hO : ∀ f ∈ O, ContinuousOn f X) (hc : ∀ i : Fin n, (fun z => z i) ∈ O)
    {K : Set (Fin n → ℂ)} : IsCompact (hull O X K) := by
  have hcl : IsClosed (hull O X K) := by
    have : hull O X K = X ∩ ⋂ f ∈ O, X ∩ (fun z => ‖f z‖) ⁻¹' Set.Iic (sSup ((fun w => ‖f w‖) '' K)) := by
      ext z; simp only [hull, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun f hf => ⟨h1, h2 f hf⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun f hf => (h2 f hf).2⟩
    rw [this]
    refine hX.inter (isClosed_biInter fun f hf => ?_)
    exact (hO f hf).norm.preimage_isClosed_of_isClosed hX isClosed_Iic
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ i, |sSup ((fun w => ‖(fun z : Fin n → ℂ => z i) w‖) '' K)|, fun z hz => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_
  refine (hz.2 _ (hc i)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun i => |sSup ((fun w => ‖(fun z : Fin n → ℂ => z i) w‖) '' K)|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)

theorem idem (hX : IsClosed X) (hO : ∀ f ∈ O, ContinuousOn f X) (hc : ∀ i : Fin n, (fun z => z i) ∈ O)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKX : K ⊆ X) : hull O X (hull O X K) = hull O X K := by
  refine le_antisymm (fun z hz => ⟨hz.1, fun f hf => (hz.2 f hf).trans ?_⟩)
    (sub hO (cpt hX hO hc) (fun z hz => hz.1))
  rcases Set.eq_empty_or_nonempty ((fun w => ‖f w‖) '' hull O X K) with h | h
  · rw [h, Real.sSup_empty]
    exact Real.sSup_nonneg (by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg _)
  · exact csSup_le h (by rintro _ ⟨w, hw, rfl⟩; exact hw.2 f hf)

def rad (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (k + 1) (g (rad g k))

theorem rad_ge (g : ℕ → ℕ) (j : ℕ) : j ≤ rad g j := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ k => simp only [rad]; exact le_max_left _ _

theorem rad_ge' (g : ℕ → ℕ) (j : ℕ) : g (rad g j) ≤ rad g (j + 1) := by
  simp only [rad]; exact le_max_right _ _

theorem exh (hX : IsClosed X) (hO : ∀ f ∈ O, ContinuousOn f X) (hc : ∀ i : Fin n, (fun z => z i) ∈ O) :
    ∃ Kj : ℕ → Set (Fin n → ℂ), ∀ j : ℕ, IsCompact (Kj j) ∧ Kj j ⊆ X ∧ hull O X (Kj j) = Kj j ∧
      X ∩ Metric.closedBall 0 j ⊆ Kj j ∧
      ∃ r : ℝ, Kj j ⊆ Metric.ball 0 r ∧ X ∩ Metric.ball 0 r ⊆ Kj (j + 1) := by
  have hL : ∀ m : ℕ, IsCompact (X ∩ Metric.closedBall (0 : Fin n → ℂ) m) :=
    fun m => (isCompact_closedBall 0 (m : ℝ)).inter_left hX
  have hb : ∀ m : ℕ, ∃ R : ℕ, hull O X (X ∩ Metric.closedBall 0 m) ⊆ Metric.ball 0 R := by
    intro m
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 (cpt hX hO hc (K := X ∩ Metric.closedBall 0 m)).isBounded
    obtain ⟨N, hN⟩ := exists_nat_gt R
    exact ⟨N, hR.trans (Metric.closedBall_subset_ball hN)⟩
  choose g hg using hb
  refine ⟨fun j => hull O X (X ∩ Metric.closedBall 0 (rad g j)), fun j => ⟨cpt hX hO hc, fun z hz => hz.1,
    idem hX hO hc (hL _) Set.inter_subset_left, ?_, g (rad g j), hg _, ?_⟩⟩
  · refine (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall ?_)).trans
      (sub hO (hL _) Set.inter_subset_left)
    exact_mod_cast rad_ge g j
  · refine (Set.inter_subset_inter_right _ (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall ?_))).trans (sub hO (hL _) Set.inter_subset_left)
    exact_mod_cast rad_ge' g j

end P4H

theorem OMA.solution : type_of% @OMA.S_mo_391014_c2.main := by
  intro n X O hX hO hc
  exact ⟨fun K hK hKX => ⟨P4H.cpt hX hO hc, P4H.sub hO hK hKX, P4H.idem hX hO hc hK hKX⟩, P4H.exh hX hO hc⟩
