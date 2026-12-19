import OMAStatements.S_mo_270431
import Mathlib
-- Credit: @pankajarm

open TopologicalSpace
open scoped Distributions

namespace OMA.X279w3

open OMA.S_mo_270431

theorem green_iff {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (P : D) (δ G : Kern Ω) (hδ : Diagonal δ) : Green P G ↔ P • G = δ := by
  constructor
  · intro h
    refine DFunLike.ext _ _ (fun f => ?_)
    refine DFunLike.ext _ _ (fun g => ?_)
    rw [h f g, hδ f g]
  · intro h f g
    rw [h, hδ f g]

theorem ret_unique {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (P : D) (δ G : Kern Ω) (r s : ((Kern Ω × D) ⧸ Rel P δ) →ₗ[D] Kern Ω)
    (hr : Retracts P δ G r) (hs : Retracts P δ G s) : r = s := by
  apply Submodule.linearMap_qext
  apply LinearMap.prod_ext
  · ext u
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply]
    rw [hr.1 u, hs.1 u]
  · apply LinearMap.ext_ring
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply]
    rw [hr.2, hs.2]

theorem part1 {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (P : D) (δ : Kern Ω) (hδ : Diagonal δ) (G : Kern Ω) :
    Green P G ↔ ∃! r, Retracts P δ G r := by
  rw [green_iff P δ G hδ]
  constructor
  · intro h
    let φ : (Kern Ω × D) →ₗ[D] Kern Ω :=
      LinearMap.fst D (Kern Ω) D + (LinearMap.toSpanSingleton D (Kern Ω) G).comp
        (LinearMap.snd D (Kern Ω) D)
    have hφ : ∀ p, φ p = p.1 + p.2 • G := fun p => rfl
    have hker : Rel P δ ≤ LinearMap.ker φ := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      show φ (δ, -P) = 0
      rw [hφ, neg_smul, h, add_neg_cancel]
    refine ⟨(Rel P δ).liftQ φ hker, ⟨fun u => ?_, ?_⟩, fun s hs => ?_⟩
    · rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hφ, zero_smul, add_zero]
    · rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hφ, one_smul, zero_add]
    · exact ret_unique P δ G _ _ hs ⟨fun u => by
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hφ, zero_smul, add_zero], by
        rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hφ, one_smul, zero_add]⟩
  · rintro ⟨r, ⟨h1, h2⟩, -⟩
    have hmem : ((δ, -P) : Kern Ω × D) ∈ Rel P δ := Submodule.subset_span rfl
    have h0 : (Rel P δ).mkQ (δ, -P) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hmem
    have hsplit : ((δ, -P) : Kern Ω × D) = (δ, 0) + (-P) • ((0 : Kern Ω), (1 : D)) := by
      ext <;> simp
    have := congrArg r h0
    rw [hsplit, map_add, map_smul, map_add, map_smul, h1, h2, map_zero, neg_smul] at this
    rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, sub_eq_zero]
    exact (sub_eq_zero.mpr (eq_neg_iff_add_eq_zero.mpr this).symm) |> fun _ => by
      have := eq_neg_iff_add_eq_zero.mpr this
      rw [neg_neg] at this
      exact this

theorem part2 {D : Type} [Ring D] {Ω : Opens ℝ} [Module D (Kern Ω)]
    (P : D) (δ : Kern Ω) (hδ : Diagonal δ) (G : Kern Ω) (hG : Green P G) (H : Kern Ω) :
    Green P H ↔ ∃! f : (D ⧸ Cyclic P) →ₗ[D] Kern Ω, H = G + f ((Cyclic P).mkQ 1) := by
  rw [green_iff P δ G hδ] at hG
  rw [green_iff P δ H hδ]
  constructor
  · intro hH
    have hm : P • (H - G) = 0 := by rw [smul_sub, hH, hG, sub_self]
    have hker : Cyclic P ≤ LinearMap.ker (LinearMap.toSpanSingleton D (Kern Ω) (H - G)) := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hm
    refine ⟨(Cyclic P).liftQ _ hker, ?_, fun f hf => ?_⟩
    · show H = G + (1 : D) • (H - G)
      rw [one_smul]; abel
    · apply Submodule.linearMap_qext
      apply LinearMap.ext_ring
      show f ((Cyclic P).mkQ 1) = (1 : D) • (H - G)
      rw [one_smul, hf]; abel
  · rintro ⟨f, hf, -⟩
    have h0 : (Cyclic P).mkQ P = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span rfl
    have hm : P • f ((Cyclic P).mkQ 1) = 0 := by
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, h0, map_zero]
    rw [hf, smul_add, hm, add_zero, hG]

end OMA.X279w3

theorem OMA.solution : type_of% @OMA.S_mo_270431.main := by
  intro D _ Ω _ P δ hδ
  exact ⟨OMA.X279w3.part1 P δ hδ, fun G hG H => OMA.X279w3.part2 P δ hδ G hG H⟩
