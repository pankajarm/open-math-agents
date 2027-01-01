import OMAStatements.S_mo_314373_c2
open Topology.Homotopy OMA.S_mo_314373_c2
open scoped unitInterval Topology

private theorem cube_paths {N X : Type} [TopologicalSpace X] {x : X}
    (p q : Ω^ N X x) : GenLoop.Homotopic p q ↔ Joined p q := by
  constructor
  · rintro ⟨H⟩
    let F : C(I, Ω^ N X x) :=
      ⟨fun t => ⟨H.toContinuousMap.curry t,
        fun y hy => (H.eq_fst t hy).trans (p.property y hy)⟩,
        H.toContinuousMap.curry.continuous.subtype_mk _⟩
    exact ⟨⟨F, GenLoop.ext _ _ (fun y => H.apply_zero y),
      GenLoop.ext _ _ (fun y => H.apply_one y)⟩⟩
  · rintro ⟨H⟩
    refine ⟨⟨⟨⟨fun z => H z.1 z.2, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
    · intro y
      change H 0 y = p y
      rw [H.source]
    · intro y
      change H 1 y = q y
      rw [H.target]
    · intro t y hy
      exact ((H t).property y hy).trans (p.property y hy).symm

theorem OMA.solution : type_of% @OMA.S_mo_314373_c2.main := by
  intro G _ _ C D
  let h := GenLoop.genLoopGenLoopEquiv (M := Fin 2) (N := Unit) (1 : G)
  have rel (p q : Ω^ (Fin 2) (Loop G) GenLoop.const) :
      GenLoop.Homotopic p q ↔ GenLoop.Homotopic (h p) (h q) := by
    rw [cube_paths, cube_paths]
    exact ⟨fun a => a.map h.continuous, fun a => by simpa using a.map h.symm.continuous⟩
  let e : D ≃ C := Quotient.congr h.toEquiv rel
  have mult : ∀ p q : D, e (p * q) = e p * e q := by
    rintro ⟨p⟩ ⟨q⟩
    refine (congrArg e (HomotopyGroup.mul_spec (p := p) (q := q)
      (i := (0 : Fin 2)))).trans (Eq.trans ?_ (HomotopyGroup.mul_spec
      (p := h p) (q := h q) (i := Sum.inl (0 : Fin 2))).symm)
    change (⟦h (GenLoop.transAt 0 q p)⟧ : C) =
      ⟦GenLoop.transAt (Sum.inl 0) (h q) (h p)⟧
    have face (f : Ω^ (Fin 2) (Loop G) GenLoop.const) (z : I^(Fin 2 ⊕ Unit)) :
        h f z = f (z ∘ Sum.inl) (z ∘ Sum.inr) := rfl
    apply congrArg (fun f : Ω^ (Fin 2 ⊕ Unit) G 1 => (⟦f⟧ : C))
    apply GenLoop.ext
    intro y
    have ul (v : I) : Function.update y (Sum.inl (0 : Fin 2)) v ∘ Sum.inl =
        Function.update (y ∘ Sum.inl) 0 v := by
      funext i
      simp [Function.update_apply]
    have ur (v : I) : Function.update y (Sum.inl (0 : Fin 2)) v ∘ Sum.inr =
        y ∘ Sum.inr := by
      funext i
      simp [Function.update_apply]
    change (GenLoop.transAt 0 q p) (y ∘ Sum.inl) (y ∘ Sum.inr) =
      (GenLoop.transAt (Sum.inl 0) (h q) (h p)) y
    simp only [GenLoop.transAt, GenLoop.coe_copy, Function.comp_apply]
    split_ifs <;> rw [face, ul, ur]
  let E : D ≃* C := { toEquiv := e, map_mul' := mult }
  refine ⟨E, fun _ => rfl, ?_⟩
  intro q
  refine ⟨E.trans q, fun _ => rfl, ?_⟩
  intro d hd
  apply MulEquiv.ext
  rintro ⟨p⟩
  exact hd p
