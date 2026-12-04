import OMAStatements.S_mo_168909
import Mathlib

namespace OMA.W295d

open scoped Manifold ContDiff TensorProduct

theorem range_fin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (t : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ ⊗[ℝ] A) :
    ∃ S : Finset A, ∀ x, OMA.S_mo_168909.canonical I M A t x ∈ Submodule.span ℝ (S : Set A) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun x => by simp⟩
  | tmul f a =>
    refine ⟨{a}, fun x => ?_⟩
    have : OMA.S_mo_168909.canonical I M A (f ⊗ₜ a) x = f x • a := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨S₁, hS₁⟩ := h₁
    obtain ⟨S₂, hS₂⟩ := h₂
    refine ⟨S₁ ∪ S₂, fun x => ?_⟩
    rw [map_add]
    have e : ((OMA.S_mo_168909.canonical I M A t₁ + OMA.S_mo_168909.canonical I M A t₂ :
        C^∞⟮I, M; 𝓘(ℝ, A), A⟯) x) =
        OMA.S_mo_168909.canonical I M A t₁ x + OMA.S_mo_168909.canonical I M A t₂ x := rfl
    rw [e]
    refine Submodule.add_mem _ (Submodule.span_mono ?_ (hS₁ x)) (Submodule.span_mono ?_ (hS₂ x))
    · intro z hz; simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hz
    · intro z hz; simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hz

noncomputable def ev (n : ℕ) : BoundedContinuousFunction ℕ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun m => if m = n then (1 : ℂ) else 0) 1 (fun m => by split_ifs <;> simp)

theorem ev_li : LinearIndependent ℝ ev := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrArg (fun F : BoundedContinuousFunction ℕ ℂ => F i) hg
  simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply,
    BoundedContinuousFunction.coe_smul, Pi.smul_apply, BoundedContinuousFunction.coe_zero,
    Pi.zero_apply] at this
  have h2 : ∀ j, (ev j) i = if i = j then (1 : ℂ) else 0 := fun j => rfl
  simp only [h2, smul_ite, smul_zero, Finset.sum_ite_eq, if_pos hi] at this
  simpa using this

end OMA.W295d

open scoped Manifold ContDiff TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168909.main) := by
  intro h
  letI : ChartedSpace (Fin 0 → ℝ) ℕ := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ ℕ := IsManifold.of_discreteTopology _
  obtain ⟨t, ht⟩ := (h (Fin 0 → ℝ) (Fin 0 → ℝ) 𝓘(ℝ, Fin 0 → ℝ) ℕ (BoundedContinuousFunction ℕ ℂ)).2
    ⟨fun n => OMA.W295d.ev n, contMDiff_of_discreteTopology⟩
  obtain ⟨S, hS⟩ := OMA.W295d.range_fin _ _ _ t
  rw [ht] at hS
  let V := Submodule.span ℝ (S : Set (BoundedContinuousFunction ℕ ℂ))
  have hli : LinearIndependent ℝ (fun n => (⟨OMA.W295d.ev n, hS n⟩ : V)) :=
    LinearIndependent.of_comp V.subtype OMA.W295d.ev_li
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

