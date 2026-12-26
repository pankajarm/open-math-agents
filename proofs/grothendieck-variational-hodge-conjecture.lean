import OMAStatements.S_grothendieck_variational_hodge_conjecture
import Mathlib

namespace OMA_H_O
open OMA.S_grothendieck_variational_hodge_conjecture
open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits

lemma val_joined {Y : TopCat.{0}} (α : BettiZero Y) {x y : Y} (h : Joined x y) :
    valueAt α x = valueAt α y := by
  have e : ZerothHomotopy.mk x = ZerothHomotopy.mk y := Quotient.sound h
  unfold valueAt
  rw [e]

lemma exists_val {Y : TopCat.{0}} (f : Y → ℚ) (hf : ∀ x y : Y, Joined x y → f x = f y) :
    ∃ α : BettiZero Y, ∀ y, valueAt α y = f y := by
  let g : ZerothHomotopy Y → ℚ := Quotient.lift f hf
  refine ⟨(Y.singularHomology₀Iso (ModuleCat.of ℚ ℚ)).hom ≫
    Sigma.desc (fun c => ModuleCat.ofHom (g c • LinearMap.id)), fun y => ?_⟩
  unfold valueAt
  rw [Iso.inv_hom_id_assoc, Sigma.ι_desc]
  change g (ZerothHomotopy.mk y) • (1 : ℚ) = f y
  rw [smul_eq_mul, mul_one]
  rfl

lemma clopen_joined {Y : Type} [TopologicalSpace Y] {U : Set Y} (hU : IsClopen U) {x y : Y}
    (h : Joined x y) (hx : x ∈ U) : y ∈ U :=
  hU.connectedComponent_subset hx (pathComponent_subset_component x h)

lemma open_of_joined {Y : Type} [TopologicalSpace Y] [LocallyPathConnectedSpace Y] {U : Set Y}
    (h : ∀ x y : Y, Joined x y → x ∈ U → y ∈ U) : IsOpen U := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  exact Filter.mem_of_superset ((IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x)) (fun y hy => h x y hy hx)

lemma clopen_of_joined {Y : Type} [TopologicalSpace Y] [LocallyPathConnectedSpace Y] {U : Set Y}
    (h : ∀ x y : Y, Joined x y → x ∈ U → y ∈ U) : IsClopen U :=
  ⟨⟨open_of_joined (fun x y hxy hx hy => hx (h y x hxy.symm hy))⟩, open_of_joined h⟩

section top
variable {X : Type} [TopologicalSpace X]

lemma comp_sub {V : Set X} (hV : IsClopen V) {x η : X} (hx : x ∈ V)
    (hx' : x ∈ closure ({η} : Set X)) : closure {η} ⊆ V :=
  (isPreconnected_singleton.closure).subset_isClopen hV ⟨x, hx', hx⟩

lemma comp_clopen (H : ∀ Z ∈ irreducibleComponents X, IsOpen Z) {η : X}
    (h : η ∈ genericPoints X) : IsClopen (closure ({η} : Set X)) :=
  ⟨isClosed_closure, H _ h⟩

lemma gen_unique [T0Space X] (H : ∀ Z ∈ irreducibleComponents X, IsOpen Z) {η θ x : X}
    (h : η ∈ genericPoints X) (h' : θ ∈ genericPoints X)
    (hx : x ∈ closure ({η} : Set X)) (hx' : x ∈ closure ({θ} : Set X)) : η = θ :=
  (inseparable_iff_closure_eq.mpr (Set.Subset.antisymm
    (comp_sub (comp_clopen H h') hx' hx) (comp_sub (comp_clopen H h) hx hx'))).eq

lemma exists_gen [QuasiSober X] (x : X) : ∃ η ∈ genericPoints X, x ∈ closure ({η} : Set X) := by
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  refine ⟨η, ?_, ?_⟩
  · change closure ({η} : Set X) ∈ irreducibleComponents X
    rw [hη.def]
    exact irreducibleComponent_mem_irreducibleComponents x
  · rw [hη.def]
    exact mem_irreducibleComponent

lemma gen_finite [T0Space X] [TopologicalSpace.NoetherianSpace X] : (genericPoints X).Finite :=
  genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

end top

/-- A finitely supported function as a cycle. -/
noncomputable def mkCycle (X : Scheme.{0}) (f : X → ℚ) (hf : f.support.Finite) :
    AlgebraicCycle X ℚ where
  toFun := f
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' := fun _ _ =>
    ⟨Set.univ, Filter.univ_mem, hf.subset Set.inter_subset_right⟩

theorem fwd (X : Scheme.{0}) [AlgebraicGeometry.IsNoetherian X] (Y : TopCat.{0})
    [LocallyPathConnectedSpace Y] (π : C(Y, X))
    (H : ∀ Z ∈ irreducibleComponents X, IsOpen Z)
    (h : ∀ U : Set Y, IsClopen U → ∃! V : Set X, IsClopen V ∧ π ⁻¹' V = U) (α : BettiZero Y) :
    ∃! z : AlgebraicCycle X ℚ, z.support ⊆ genericPoints X ∧
      ∀ η ∈ genericPoints X, ∀ y : Y, π y ∈ closure {η} → z η = valueAt α y := by
  classical
  have hne : ∀ η ∈ genericPoints X, ∃ y : Y, π y ∈ closure {η} := by
    intro η hη
    by_contra hc
    push Not at hc
    have := (h ∅ isClopen_empty).unique (y₁ := closure {η}) (y₂ := ∅)
      ⟨comp_clopen H hη, Set.eq_empty_iff_forall_notMem.mpr hc⟩ ⟨isClopen_empty, rfl⟩
    exact Set.notMem_empty η (this ▸ subset_closure rfl)
  have hconst : ∀ η ∈ genericPoints X, ∀ y y' : Y, π y ∈ closure {η} → π y' ∈ closure {η} →
      valueAt α y = valueAt α y' := by
    intro η hη y y' hy hy'
    have hU : IsClopen {t : Y | valueAt α t = valueAt α y} :=
      clopen_of_joined (fun a b hab ha => (val_joined α hab).symm.trans ha)
    obtain ⟨V, ⟨hV, hVU⟩, -⟩ := h _ hU
    have h1 : y ∈ π ⁻¹' V := by rw [hVU]; rfl
    have h2 : y' ∈ π ⁻¹' V := comp_sub hV h1 hy hy'
    rw [hVU] at h2
    exact h2.symm
  let f : X → ℚ := fun η => if hη : η ∈ genericPoints X then valueAt α (hne η hη).choose else 0
  have hf : f.support ⊆ genericPoints X := by
    intro x hx
    by_contra hc
    exact hx (dif_neg hc)
  refine ⟨mkCycle X f (gen_finite.subset hf), ⟨hf, ?_⟩, ?_⟩
  · intro η hη y hy
    change f η = _
    simp only [f, dif_pos hη]
    exact hconst η hη _ _ (hne η hη).choose_spec hy
  · rintro z ⟨hz, hz'⟩
    refine Function.locallyFinsuppWithin.ext (fun x => ?_)
    change z x = f x
    by_cases hx : x ∈ genericPoints X
    · simp only [f, dif_pos hx]
      exact hz' x hx _ (hne x hx).choose_spec
    · simp only [f, dif_neg hx]
      by_contra hc
      exact hx (hz hc)

theorem bwd (X : Scheme.{0}) [AlgebraicGeometry.IsNoetherian X] (Y : TopCat.{0})
    (π : C(Y, X))
    (H : ∀ Z ∈ irreducibleComponents X, IsOpen Z)
    (h : ∀ α : BettiZero Y, ∃! z : AlgebraicCycle X ℚ, z.support ⊆ genericPoints X ∧
      ∀ η ∈ genericPoints X, ∀ y : Y, π y ∈ closure {η} → z η = valueAt α y)
    (U : Set Y) (hU : IsClopen U) : ∃! V : Set X, IsClopen V ∧ π ⁻¹' V = U := by
  classical
  obtain ⟨α, hα⟩ := exists_val (Y := Y) (fun y => if y ∈ U then 1 else 0) (by
    intro x y hxy
    have : x ∈ U ↔ y ∈ U := ⟨clopen_joined hU hxy, clopen_joined hU hxy.symm⟩
    simp only [this])
  obtain ⟨z, ⟨hz, hz'⟩, hzu⟩ := h α
  have hne : ∀ η ∈ genericPoints X, ∃ y : Y, π y ∈ closure {η} := by
    intro η hη
    by_contra hc
    push Not at hc
    have hs : (Function.update z η (z η + 1)).support ⊆ genericPoints X := by
      intro x hx
      by_cases hxe : x = η
      · exact hxe ▸ hη
      · apply hz
        simpa [Function.update_of_ne hxe] using hx
    have := hzu (mkCycle X _ (gen_finite.subset hs)) ⟨hs, by
      intro θ hθ y hy
      have : θ ≠ η := fun e => hc y (e ▸ hy)
      change Function.update z η (z η + 1) θ = _
      rw [Function.update_of_ne this]
      exact hz' θ hθ y hy⟩
    have h2 : Function.update z η (z η + 1) η = z η := congrArg (fun c => c η) this
    rw [Function.update_self] at h2
    linarith
  let S : Set X := {η | η ∈ genericPoints X ∧ z η = 1}
  have hS : S.Finite := gen_finite.subset (fun _ hx => hx.1)
  refine ⟨⋃ η ∈ S, closure {η}, ⟨hS.isClopen_biUnion (fun η hη => comp_clopen H hη.1), ?_⟩, ?_⟩
  · ext y
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨η, hη, hy⟩
      have := hz' η hη.1 y hy
      rw [hη.2, hα] at this
      by_contra hc
      simp [hc] at this
    · intro hy
      obtain ⟨η, hη, hyη⟩ := exists_gen (π y)
      exact ⟨η, ⟨hη, by rw [hz' η hη y hyη, hα]; simp [hy]⟩, hyη⟩
  · have key : ∀ V W : Set X, IsClopen V → IsClopen W → π ⁻¹' V = π ⁻¹' W → V ⊆ W := by
      intro V W hV hW e x hx
      obtain ⟨η, hη, hxη⟩ := exists_gen x
      obtain ⟨y, hy⟩ := hne η hη
      have h1 : y ∈ π ⁻¹' V := comp_sub hV hx hxη hy
      rw [e] at h1
      exact comp_sub hW h1 hy hxη
    rintro V ⟨hV, hVU⟩
    have hW : IsClopen (⋃ η ∈ S, closure ({η} : Set X)) :=
      hS.isClopen_biUnion (fun η hη => comp_clopen H hη.1)
    have hWU : π ⁻¹' (⋃ η ∈ S, closure ({η} : Set X)) = U := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨η, hη, hy⟩
        have := hz' η hη.1 y hy
        rw [hη.2, hα] at this
        by_contra hc
        simp [hc] at this
      · intro hy
        obtain ⟨η, hη, hyη⟩ := exists_gen (π y)
        exact ⟨η, ⟨hη, by rw [hz' η hη y hyη, hα]; simp [hy]⟩, hyη⟩
    exact Set.Subset.antisymm (key _ _ hV hW (hVU.trans hWU.symm))
      (key _ _ hW hV (hWU.trans hVU.symm))

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_grothendieck_variational_hodge_conjecture.main := by
  intro X _ Y _ π H
  exact ⟨OMA_H_O.fwd X Y π H, OMA_H_O.bwd X Y π H⟩
