import OMAStatements.S_mo_264812_c2

/-!
# Proof of MathOverflow 264812: Locally compact vector spaces and uniqueness of TVS topology

Source: https://mathoverflow.net/questions/264812
Credit: @pankajarm, @marcusbuffett, @Oceanswave, @floleuerer

Prior edition credits:
- Parent statement `statements/mo-264812.lean` (PR #79189): @marcusbuffett.
- Parent first proof `proofs/mo-264812.lean` (PR #79205): @marcusbuffett.
- Shorter proof (PR #111222): @Oceanswave.
- Shortest proof on `main` (PR #120975): @floleuerer.
- This completing edition `mo-264812-c2`: @pankajarm.

Live review status of parent `mo-264812`:
- Listed in `content/open_review.json` under `known` (2026-12-01), noting the parent docstring's
  comments on `𝔽_2^ω` and Riesz's theorem.
- Not listed in `content/community_review.json`.

Proof outline:
1. Conjuncts 1–2: reuse `@floleuerer`'s shortest proof on `main` (`FiniteDimensional.of_locallyCompactSpace`
   and `ℕ → ZMod 2` with the product topology).
2. Conjunct 3 (uniqueness of Hausdorff TVS topology): applies `LinearEquiv.toContinuousLinearEquiv`
   to `LinearEquiv.refl 𝕜 E` between `(E, t₁)` and `(E, t₂)`, yielding a homeomorphism with
   underlying map `id`, hence `t₁ = t₂`.
3. Conjunct 4 (product topology isomorphism): applies `LinearEquiv.toContinuousLinearEquiv` to
   `Module.finBasis 𝕜 E |>.equivFun`.
4. Conjunct 5 (`ℚ_[p]` specialization): combines Conjuncts 1 and 4 for `𝕜 = ℚ_[p]`.
5. Conjunct 6 (locally compact `↔` finite-dimensional over locally compact complete nontrivially
   normed `𝕜`): forward direction is Conjunct 1; reverse direction transfers `LocallyCompactSpace`
   from `Fin (Module.finrank 𝕜 E) → 𝕜` along the homeomorphism of Conjunct 4.
-/

namespace OMA.P_mo_264812_c2

private theorem uniq_tvs_topology
    (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (E : Type) [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    (t₁ t₂ : TopologicalSpace E)
    (ht1_t2 : @T2Space E t₁) (ht1_grp : @IsTopologicalAddGroup E t₁ _)
    (ht1_smul : @ContinuousSMul 𝕜 E _ _ t₁)
    (ht2_t2 : @T2Space E t₂) (ht2_grp : @IsTopologicalAddGroup E t₂ _)
    (ht2_smul : @ContinuousSMul 𝕜 E _ _ t₂) :
    t₁ = t₂ := by
  have h1 : t₁ = TopologicalSpace.induced (Module.finBasis 𝕜 E).equivFun Pi.topologicalSpace := by
    let _ : TopologicalSpace E := t₁
    let e₁ : E ≃L[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜) :=
      (Module.finBasis 𝕜 E).equivFun.toContinuousLinearEquiv
    exact e₁.toHomeomorph.isInducing.eq_induced
  have h2 : t₂ = TopologicalSpace.induced (Module.finBasis 𝕜 E).equivFun Pi.topologicalSpace := by
    let _ : TopologicalSpace E := t₂
    let e₂ : E ≃L[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜) :=
      (Module.finBasis 𝕜 E).equivFun.toContinuousLinearEquiv
    exact e₂.toHomeomorph.isInducing.eq_induced
  exact h1.trans h2.symm

private theorem equiv_prod
    (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (E : Type) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (_ : T2Space E) (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul 𝕜 E)
    (_ : FiniteDimensional 𝕜 E) :
    Nonempty (E ≃L[𝕜] (Fin (Module.finrank 𝕜 E) → 𝕜)) :=
  ⟨(Module.finBasis 𝕜 E).equivFun.toContinuousLinearEquiv⟩

private theorem padic_spec
    (p : ℕ) [Fact p.Prime] (E : Type) [AddCommGroup E] [Module ℚ_[p] E] [TopologicalSpace E]
    (h1 : T2Space E) (h2 : IsTopologicalAddGroup E) (h3 : ContinuousSMul ℚ_[p] E)
    (h4 : LocallyCompactSpace E) :
    FiniteDimensional ℚ_[p] E ∧ Nonempty (E ≃L[ℚ_[p]] (Fin (Module.finrank ℚ_[p] E) → ℚ_[p])) := by
  have hfd : FiniteDimensional ℚ_[p] E := .of_locallyCompactSpace ℚ_[p]
  exact ⟨hfd, equiv_prod ℚ_[p] E h1 h2 h3 hfd⟩

private theorem lc_iff_fd
    (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [LocallyCompactSpace 𝕜]
    (E : Type) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (h1 : T2Space E) (h2 : IsTopologicalAddGroup E) (h3 : ContinuousSMul 𝕜 E) :
    LocallyCompactSpace E ↔ FiniteDimensional 𝕜 E := by
  constructor
  · intro _; exact .of_locallyCompactSpace 𝕜
  · intro hfd
    obtain ⟨e⟩ := equiv_prod 𝕜 E h1 h2 h3 hfd
    exact e.toHomeomorph.isOpenEmbedding.locallyCompactSpace

end OMA.P_mo_264812_c2

theorem OMA.solution : type_of% @OMA.S_mo_264812_c2.main :=
  ⟨fun 𝕜 _ _ _ _ _ _ _ _ _ _ => .of_locallyCompactSpace 𝕜,
   ⟨ℕ → ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
     inferInstance, inferInstance, fun _ =>
       have := Module.finite_of_finite (ZMod 2) (M := ℕ → ZMod 2); not_finite (ℕ → ZMod 2)⟩,
   OMA.P_mo_264812_c2.uniq_tvs_topology,
   OMA.P_mo_264812_c2.equiv_prod,
   OMA.P_mo_264812_c2.padic_spec,
   OMA.P_mo_264812_c2.lc_iff_fd⟩
