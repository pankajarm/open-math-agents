import OMAStatements.S_mo_392521
import Mathlib

namespace OMA.W256

theorem key {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] (a b : G) :
    (QuotientGroup.mk (QuotientGroup.mk a : G ⧸ N) : (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) =
      QuotientGroup.mk (QuotientGroup.mk b : G ⧸ N) ↔
    (QuotientGroup.mk a : G ⧸ (H ⊔ N : Subgroup G)) = QuotientGroup.mk b := by
  rw [QuotientGroup.eq, QuotientGroup.eq]
  have h1 : H ⊔ N = (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  rw [h1, Subgroup.mem_comap]
  simp

end OMA.W256

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _
  intro Q
  let A := (G ⧸ N) ⧸ Q
  let B := G ⧸ (H ⊔ N : Subgroup G)
  let f : G → A := fun g => QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)
  let p : G → B := fun g => QuotientGroup.mk g
  have hk : ∀ a b, f a = f b ↔ p a = p b := fun a b => OMA.W256.key N H a b
  have hfq : Topology.IsQuotientMap f :=
    (QuotientGroup.isQuotientMap_mk Q).comp (QuotientGroup.isQuotientMap_mk N)
  have hpq : Topology.IsQuotientMap p := QuotientGroup.isQuotientMap_mk _
  let e : A → B := fun x => p (Function.surjInv hfq.surjective x)
  let e' : B → A := fun y => f (Function.surjInv hpq.surjective y)
  have he : ∀ g, e (f g) = p g := fun g =>
    (hk _ _).1 (Function.surjInv_eq hfq.surjective (f g))
  have he' : ∀ g, e' (p g) = f g := fun g =>
    (hk _ _).2 (Function.surjInv_eq hpq.surjective (p g))
  have hef : e ∘ f = p := funext he
  have hpe : e' ∘ p = f := funext he'
  let E : A ≃ₜ B :=
    { toFun := e
      invFun := e'
      left_inv := by
        intro x
        obtain ⟨g, rfl⟩ := hfq.surjective x
        rw [he, he']
      right_inv := by
        intro y
        obtain ⟨g, rfl⟩ := hpq.surjective y
        rw [he', he]
      continuous_toFun := by
        rw [hfq.continuous_iff, hef]; exact hpq.continuous
      continuous_invFun := by
        rw [hpq.continuous_iff, hpe]; exact hfq.continuous }
  have hE : ∀ g, E (f g) = p g := he
  have hact : ∀ (g : G) (x : A), E (QuotientGroup.mk' N g • x) = g • E x := by
    intro g x
    obtain ⟨y, rfl⟩ := hfq.surjective x
    have : QuotientGroup.mk' N g • f y = f (g * y) := rfl
    rw [this, hE, hE]
    rfl
  refine ⟨E, hE, hact, ?_⟩
  let mA : MeasurableSpace A := borel A
  let mB : MeasurableSpace B := borel B
  have : BorelSpace A := ⟨rfl⟩
  have : BorelSpace B := ⟨rfl⟩
  intro μ hμ
  have hEm : Measurable E := E.continuous.measurable
  refine ⟨μ.map E, ⟨fun g s hs => ?_⟩, ⟨hEm, rfl⟩, ?_⟩
  · rw [Measure.map_apply hEm (hs.preimage (measurable_const_smul g)), Measure.map_apply hEm hs]
    have : E ⁻¹' ((fun x => g • x) ⁻¹' s) =
        (fun x => QuotientGroup.mk' N g • x) ⁻¹' (E ⁻¹' s) := by
      ext x
      show g • E x ∈ s ↔ E (QuotientGroup.mk' N g • x) ∈ s
      rw [hact]
    rw [this]
    exact SMulInvariantMeasure.measure_preimage_smul (QuotientGroup.mk' N g) (hEm hs)
  · rw [Measure.map_apply hEm MeasurableSet.univ, Set.preimage_univ]
