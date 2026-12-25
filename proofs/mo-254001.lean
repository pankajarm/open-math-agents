import OMAStatements.S_mo_254001

namespace OMA.S_mo_254001.Sol7

open OMA.S_mo_254001
open scoped unitInterval

theorem part1 {E S : Type} [TopologicalSpace E] [TopologicalSpace S] (p : C(E, S))
    (hp : SquareLifting p) [SimplyConnectedSpace S] (b : S) (x : p ⁻¹' {b}) :
    Function.Surjective (FundamentalGroup.map (fibreIncl p b) x) := by
  intro g
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  have hx : p x.1 = b := x.2
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (γ.map p.continuous) (Path.refl (p x.1))
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := hp F.toHomotopy.toContinuousMap γ.toContinuousMap
    (ContinuousMap.const I x.1) (ContinuousMap.const I x.1)
    (fun s => by
      have := F.apply_zero s
      exact this.symm)
    (fun t => (F.source t).symm) (fun t => (F.target t).symm) γ.source.symm γ.target.symm
  have hmem : ∀ s : I, G (1, s) ∈ p ⁻¹' {b} := by
    intro s
    show p (G (1, s)) ∈ ({b} : Set S)
    rw [hG1]
    have := F.apply_one s
    change F.toHomotopy.toContinuousMap (1, s) = p x.1 at this
    rw [this, hx]; rfl
  let δ : Path x x :=
    { toFun := fun s => ⟨G (1, s), hmem s⟩
      continuous_toFun := Continuous.subtype_mk
        (G.continuous.comp (Continuous.prodMk continuous_const continuous_id)) hmem
      source' := Subtype.ext (hG3 1)
      target' := Subtype.ext (hG4 1) }
  refine ⟨Path.Homotopic.Quotient.mk δ, ?_⟩
  show Path.Homotopic.Quotient.mk (δ.map (fibreIncl p b).continuous) = Path.Homotopic.Quotient.mk γ
  rw [Path.Homotopic.Quotient.eq]
  refine Path.Homotopic.symm ⟨?_⟩
  exact
    { toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hG2
      map_one_left := fun s => rfl
      prop' := by
        intro t s hs
        rcases hs with hs | hs
        · rw [hs]; show G (t, 0) = γ 0; rw [hG3, γ.source]; rfl
        · rw [Set.mem_singleton_iff] at hs
          rw [hs]; show G (t, 1) = γ 1; rw [hG4, γ.target]; rfl }

theorem part2 {E X0 : Type} [TopologicalSpace E] [TopologicalSpace X0]
    (i : C(X0, E)) (r : C(E, X0)) (hri : r.comp i = ContinuousMap.id X0)
    (hir : (i.comp r).Homotopic (ContinuousMap.id E)) (x : E) :
    Function.Surjective (FundamentalGroup.map r x) := by
  let hequiv : ContinuousMap.HomotopyEquiv E X0 :=
    { toFun := r, invFun := i, left_inv := hir,
      right_inv := by rw [hri] }
  intro g
  obtain ⟨a, ha⟩ := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv hequiv).fullyFaithfulFunctor.map_surjective
    (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk x) g
  exact ⟨a, ha⟩

end OMA.S_mo_254001.Sol7

open OMA.S_mo_254001.Sol7 in
theorem OMA.solution : type_of% @OMA.S_mo_254001.main := by
  intro E S X0 _ _ _ p i r hp hS hri hir b x
  refine ⟨part1 p hp b x, ?_⟩
  exact (part2 i r hri hir x.1).comp (part1 p hp b x)
