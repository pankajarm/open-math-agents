import OMAStatements.S_mo_271129_c2
open OMA.S_mo_271129_c2 TopologicalSpace Topology

variable {X : Type} [TopologicalSpace X]

private theorem down_cont : Continuous (down (X := X)) := by
  change Continuous[compactlyGenerated.{0} X, inferInstance] (id : X → X)
  exact continuous_from_compactlyGenerated id (fun _ g => g.continuous)

private theorem lift_test {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {f : S → X} (hf : Continuous f) : Continuous (liftK ∘ f) := by
  let I := (T : CompHaus.{0}) × C(T,X)
  let i : I := ⟨CompHaus.of S, ⟨f, hf⟩⟩
  let ev : (Σ i : I, i.1) → X := fun z => z.1.2 z.2
  have h : Continuous (liftK ∘ ev) := by
    change Continuous[inferInstance, coinduced ev inferInstance] ev
    exact continuous_coinduced_rng
  have hs : Continuous (Sigma.mk (β := fun j : I => j.1) i) := continuous_sigmaMk
  exact h.comp hs

private theorem joinedK (x y : X) : Joined x y ↔ Joined (liftK x) (liftK y) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨⟨⟨liftK ∘ p, lift_test p.continuous⟩,
      congrArg liftK p.source, congrArg liftK p.target⟩⟩
  · exact fun h => h.map down_cont

theorem OMA.solution : type_of% @OMA.S_mo_271129_c2.main := by
  intro X _
  refine ⟨?_, down_cont, ?_, ?_, ?_⟩
  · apply compactlyGeneratedSpace_of_continuous_maps
    intro Y _ f h
    change Continuous[compactlyGenerated.{0} X, inferInstance] (fun x : X => f (liftK x))
    apply continuous_from_compactlyGenerated
    intro S g
    exact h S (liftK ∘ g) (lift_test g.continuous)
  · intro n x
    let L : GenLoop (Fin n) (K X) x ≃ GenLoop (Fin n) X (down x) := {
      toFun := fun f => ⟨⟨down ∘ f, down_cont.comp f.val.continuous⟩,
        fun t ht => congrArg down (f.2 t ht)⟩
      invFun := fun g => ⟨⟨liftK ∘ g, lift_test g.val.continuous⟩,
        fun t ht => congrArg liftK (g.2 t ht)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    have lift_rel (f g : GenLoop (Fin n) (K X) x) :
        GenLoop.Homotopic f g ↔ GenLoop.Homotopic (L f) (L g) := by
      constructor
      · rintro ⟨H⟩
        refine ⟨⟨⟨⟨down ∘ H, down_cont.comp H.continuous_toFun⟩, ?_, ?_⟩, ?_⟩⟩
        · exact fun t => congrArg down (H.apply_zero t)
        · exact fun t => congrArg down (H.apply_one t)
        · exact fun t y hy => congrArg down (H.eq_fst t hy)
      · rintro ⟨H⟩
        refine ⟨⟨⟨⟨liftK ∘ H, lift_test H.continuous_toFun⟩, ?_, ?_⟩, ?_⟩⟩
        · exact fun t => congrArg liftK (H.apply_zero t)
        · exact fun t => congrArg liftK (H.apply_one t)
        · exact fun t y hy => congrArg liftK (H.eq_fst t hy)
    exact ⟨L, Quotient.congr L lift_rel, fun _ _ => rfl, fun _ => rfl⟩
  · intro m e
    constructor
    · intro h a
      obtain ⟨b, p, q⟩ := h (down a)
      exact ⟨liftK b, (joinedK _ _).mp p, (joinedK _ _).mp q⟩
    · intro h a
      obtain ⟨b, p, q⟩ := h (liftK a)
      exact ⟨down b, (joinedK _ _).mpr p, (joinedK _ _).mpr q⟩
  · intro A _ r op h
    let raw : A × (Fin r → K X) → X := fun p => op (p.1, down ∘ p.2)
    have hr : Continuous raw := h.comp (continuous_fst.prodMk
      (continuous_pi fun i => down_cont.comp ((continuous_apply i).comp continuous_snd)))
    change Continuous[compactlyGenerated.{0} (A × (Fin r → K X)), inferInstance] (liftK ∘ raw)
    apply continuous_from_compactlyGenerated
    exact fun S g => lift_test (hr.comp g.continuous)
