import OMAStatements.S_mo_429513
import Mathlib

open ContinuousMap Topology

universe u

namespace W41W

lemma eq_of_homotopic_discrete {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁) : f₀ = f₁ := by
  obtain ⟨F⟩ := h
  ext x
  have hc : Continuous fun t : unitInterval => F (t, x) :=
    F.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) hc
    (x := 0) (y := 1)
  simpa using this

abbrev BT {D : Type u} (S : Set D) : Type u := Option {d : D // d ∉ S}
instance {D : Type u} (S : Set D) : TopologicalSpace (BT S) := ⊥
instance {D : Type u} (S : Set D) : DiscreteTopology (BT S) := ⟨rfl⟩

lemma dom_of_prod {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (h : OMA.S_mo_429513.ProductSplit A X) : OMA.S_mo_429513.DominatedBy A X := by
  obtain ⟨B, ⟨b₀⟩, ⟨e⟩⟩ := h
  let incl : C(A, A × B) := ⟨fun x => (x, b₀), Continuous.prodMk continuous_id continuous_const⟩
  exact ⟨(ContinuousMap.fst).comp e.toFun, e.invFun.comp incl,
    (Homotopic.refl (ContinuousMap.fst : C(A × B, A))).comp (e.right_inv.comp (Homotopic.refl incl))⟩

lemma dom_of_wedge {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    (h : OMA.S_mo_429513.WedgeSplit A X) : OMA.S_mo_429513.DominatedBy A X := by
  obtain ⟨B, a, b, ⟨e⟩⟩ := h
  let r : C(OMA.S_mo_429513.Wedge a b, A) :=
    ⟨Quot.lift (Sum.elim id (fun _ => a)) (by rintro s t ⟨rfl, rfl⟩; rfl),
      continuous_quot_lift _ (continuous_id.sumElim continuous_const)⟩
  let incl : C(A, OMA.S_mo_429513.Wedge a b) :=
    ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩
  exact ⟨r.comp e.toFun, e.invFun.comp incl,
    (Homotopic.refl r).comp (e.right_inv.comp (Homotopic.refl incl))⟩


abbrev WW {A D : Type u} (a : A) (S : Set D) : Type u :=
  OMA.S_mo_429513.Wedge a (none : BT S)

lemma wedge_of_dom {X A : Type u} [TopologicalSpace X] [TopologicalSpace A] (hX : Nonempty X)
    (hD : OMA.S_mo_429513.DiscreteHomotopyType X) (hdom : OMA.S_mo_429513.DominatedBy A X) :
    OMA.S_mo_429513.WedgeSplit A X := by
  classical
  obtain ⟨D, hDd, ⟨e⟩⟩ := hD
  haveI := hDd
  obtain ⟨f, g, hfg⟩ := hdom
  obtain ⟨x0⟩ := hX
  set a : A := f x0 with ha
  set p : C(X, D) := e.toFun with hp
  set q : C(D, X) := e.invFun with hq
  have hK : (f.comp ((q.comp p).comp g)).Homotopic (ContinuousMap.id A) :=
    ((Homotopic.refl f).comp (e.left_inv.comp (Homotopic.refl g))).trans hfg
  have hpg : ∀ x, p (g (f (q (p (g x))))) = p (g x) := by
    have := eq_of_homotopic_discrete ((Homotopic.refl (p.comp g)).comp hK)
    intro x
    exact DFunLike.congr_fun this x
  obtain ⟨K⟩ := hK
  let S : Set D := Set.range (fun x => p (g x))
  let ψf : D → (WW a S) := fun d =>
    if h : d ∈ S then Quot.mk _ (Sum.inl (f (q d))) else Quot.mk _ (Sum.inr (some ⟨d, h⟩))
  let ψ : C(D, (WW a S)) := ⟨ψf, continuous_of_discreteTopology⟩
  let χf : A ⊕ BT S → D := Sum.elim (fun x => p (g x))
    (fun o => Option.elim o (p (g a)) (fun d => d.1))
  let χ : C((WW a S), D) := ⟨Quot.lift χf (by rintro s t ⟨rfl, rfl⟩; rfl),
    continuous_quot_lift _ (Continuous.sumElim (p.continuous.comp g.continuous)
      continuous_of_discreteTopology)⟩
  have hχψ : χ.comp ψ = ContinuousMap.id D := by
    ext d
    by_cases h : d ∈ S
    · obtain ⟨x, rfl⟩ := h
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
      show χ (ψf (p (g x))) = p (g x)
      rw [show ψf (p (g x)) = Quot.mk _ (Sum.inl (f (q (p (g x))))) from dif_pos ⟨x, rfl⟩]
      exact hpg x
    · simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
      show χ (ψf d) = d
      rw [show ψf d = Quot.mk _ (Sum.inr (some ⟨d, h⟩)) from dif_neg h]
      rfl
  let hAf : unitInterval × A → (WW a S) := fun p => Quot.mk _ (Sum.inl (K p))
  let hBf : unitInterval × BT S → (WW a S) := fun p => match p.2 with
    | none => Quot.mk _ (Sum.inl (K (p.1, a)))
    | some d => Quot.mk _ (Sum.inr (some d))
  have hAc : Continuous hAf := continuous_quot_mk.comp (continuous_inl.comp K.continuous)
  have hBc : Continuous hBf := by
    rw [continuous_prod_of_discrete_right]
    intro o
    cases o with
    | none => exact continuous_quot_mk.comp (continuous_inl.comp
        (K.continuous.comp (Continuous.prodMk continuous_id continuous_const)))
    | some d => exact continuous_const
  let Gs : unitInterval × (A ⊕ BT S) → (WW a S) := fun p => match p.2 with
    | Sum.inl x => hAf (p.1, x)
    | Sum.inr o => hBf (p.1, o)
  have hGs : Gs = (Sum.elim hAf hBf) ∘ (Homeomorph.prodSumDistrib) := by
    funext ⟨t, s⟩
    cases s <;> rfl
  have hGsc : Continuous Gs := by
    rw [hGs]
    exact (hAc.sumElim hBc).comp (Homeomorph.prodSumDistrib).continuous
  let Gf : unitInterval × (WW a S) → (WW a S) := fun tw => Quot.lift (fun s => Gs (tw.1, s))
    (by rintro s t ⟨rfl, rfl⟩; rfl) tw.2
  have hGc : Continuous Gf :=
    (isQuotientMap_quot_mk).continuous_lift_prod_right (f := Quot.mk _) hGsc
  let G : ContinuousMap.Homotopy (ψ.comp χ) (ContinuousMap.id (WW a S)) :=
    { toFun := Gf
      continuous_toFun := hGc
      map_zero_left := by
        intro w
        induction w using Quot.ind with
        | mk s =>
          rcases s with x | o
          · show Quot.mk _ (Sum.inl (K (0, x))) = ψf (p (g x))
            rw [show ψf (p (g x)) = Quot.mk _ (Sum.inl (f (q (p (g x))))) from dif_pos ⟨x, rfl⟩,
              K.apply_zero]
            rfl
          · cases o with
            | none =>
              show Quot.mk _ (Sum.inl (K (0, a))) = ψf (p (g a))
              rw [show ψf (p (g a)) = Quot.mk _ (Sum.inl (f (q (p (g a))))) from
                dif_pos ⟨a, rfl⟩, K.apply_zero]
              rfl
            | some d =>
              show Quot.mk _ (Sum.inr (some d)) = ψf d.1
              rw [show ψf d.1 = Quot.mk _ (Sum.inr (some ⟨d.1, d.2⟩)) from dif_neg d.2]
      map_one_left := by
        intro w
        induction w using Quot.ind with
        | mk s =>
          rcases s with x | o
          · show Quot.mk _ (Sum.inl (K (1, x))) = Quot.mk _ (Sum.inl x)
            rw [K.apply_one]
            rfl
          · cases o with
            | none =>
              show Quot.mk _ (Sum.inl (K (1, a))) = Quot.mk _ (Sum.inr none)
              rw [K.apply_one]
              exact Quot.sound ⟨rfl, rfl⟩
            | some d => rfl }
  let E : ContinuousMap.HomotopyEquiv D (WW a S) :=
    { toFun := ψ
      invFun := χ
      left_inv := by rw [hχψ]
      right_inv := ⟨G⟩ }
  exact ⟨TopCat.of (BT S), a, (none : BT S), ⟨e.trans E⟩⟩

end W41W

open W41W in
theorem OMA.solution : type_of% @OMA.S_mo_429513.main := by
  have hDB : DiscreteTopology (TopCat.of Bool) := (inferInstance : DiscreteTopology Bool)
  refine ⟨⟨TopCat.of Bool, fun A _ => ?_, fun Y hY ⟨e⟩ => ?_⟩, fun X A _ _ hX hD => ?_⟩
  · have hD : OMA.S_mo_429513.DiscreteHomotopyType (TopCat.of Bool) :=
      ⟨TopCat.of Bool, hDB, ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
    have hX : Nonempty (TopCat.of Bool) := ⟨(true : Bool)⟩
    exact ⟨fun h => Or.inr (wedge_of_dom hX hD h), fun h => h.elim dom_of_prod dom_of_wedge⟩
  · have h1 := eq_of_homotopic_discrete e.left_inv
    have h2 : e.invFun (e.toFun (true : Bool)) = e.invFun (e.toFun (false : Bool)) :=
      PreconnectedSpace.constant hY e.invFun.continuous
    have h3 := DFunLike.congr_fun h1 (true : Bool)
    have h4 := DFunLike.congr_fun h1 (false : Bool)
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at h3 h4
    rw [h3, h4] at h2
    exact Bool.noConfusion h2
  · exact ⟨wedge_of_dom hX hD, fun h => Or.inr (wedge_of_dom hX hD h),
      fun h => h.elim dom_of_prod dom_of_wedge⟩
