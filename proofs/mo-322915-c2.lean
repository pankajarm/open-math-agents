import OMAStatements.S_mo_322915_c2
import Mathlib

namespace MO322915B

open OMA.S_mo_322915_c2

lemma rank_E : 1 < Module.rank ℝ E := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
  simp only [Fintype.card_fin]
  norm_cast

instance connS3 : ConnectedSpace S3 :=
  Subtype.connectedSpace (isConnected_sphere rank_E 0 (by norm_num))

instance connOrbits (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) : ConnectedSpace (Orbits Γ) :=
  Quotient.instConnectedSpace

lemma discrete_case {Y : Type} [TopologicalSpace Y] [ConnectedSpace Y]
    (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    Nonempty (Classes Y X ≃ X) := by
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  have hconst : ∀ f : C(Y, X), ∀ y, f y = f y0 := fun f y =>
    PreconnectedSpace.constant inferInstance f.continuous
  let Φ : Classes Y X → X := Quotient.lift (fun f : C(Y, X) => f y0) (by
    rintro f g ⟨H⟩
    have hc : Continuous (fun t : unitInterval => H (t, y0)) := by fun_prop
    have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval) hc
      (x := 0) (y := 1)
    simpa using h)
  refine ⟨Equiv.mk Φ (fun x => ⟦ContinuousMap.const Y x⟧) ?_ (fun x => rfl)⟩
  intro c
  induction c using Quotient.inductionOn with
  | h f =>
    apply Quotient.sound
    have : ContinuousMap.const Y (f y0) = f := by
      ext y; exact (hconst f y).symm
    show (ContinuousMap.const Y (f y0)).Homotopic f
    rw [this]

lemma contractible_case {Y : Type} [TopologicalSpace Y] [Nonempty Y]
    (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    Nonempty (Classes Y X) ∧ Subsingleton (Classes Y X) := by
  obtain ⟨hv⟩ := ContractibleSpace.hequiv_unit X
  refine ⟨⟨⟦ContinuousMap.const Y (hv.invFun ())⟧⟩, ⟨?_⟩⟩
  intro a b
  induction a using Quotient.inductionOn with
  | h f =>
  induction b using Quotient.inductionOn with
  | h g =>
    apply Quotient.sound
    obtain ⟨p, hp⟩ := (id_nullhomotopic X).comp_left f
    obtain ⟨q, hq⟩ := (id_nullhomotopic X).comp_left g
    have hpq : (ContinuousMap.const Y p).Homotopic (ContinuousMap.const Y q) :=
      (ContinuousMap.homotopic_const_iff).2 (PathConnectedSpace.joined p q)
    have hf : (ContinuousMap.id X).comp f = f := rfl
    have hg : (ContinuousMap.id X).comp g = g := rfl
    rw [hf] at hp; rw [hg] at hq
    exact (hp.trans hpq).trans hq.symm

end MO322915B

open OMA.S_mo_322915_c2 MO322915B in
theorem OMA.solution : type_of% @OMA.S_mo_322915_c2.main := by
  intro Γ _
  exact ⟨fun X _ _ => discrete_case X, fun X _ _ => contractible_case X⟩
