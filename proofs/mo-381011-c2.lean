import OMAStatements.S_mo_381011_c2
open ContinuousMap Set

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_381011_c2.main := by
  intro X G E _ _ _ _ _ _ _ _ _ _
  refine ⟨inferInstance, ?_⟩
  let e := chartAt E (1 : G)
  let U := {g : C(X,G) | MapsTo g univ e.source}
  let V := {u : C(X,E) | MapsTo u univ e.target}
  let F := fun g : C(X,G) => mkD (fun x => e (g x)) (0 : C(X,E))
  let K := fun u : C(X,E) => mkD (fun x => e.symm (u x)) (1 : C(X,G))
  have hf (g : C(X,G)) (hg : g ∈ U) (x : X) : F g x = e (g x) :=
    mkD_apply_of_continuous (e.continuousOn.comp_continuous g.continuous (fun y => hg (mem_univ y)))
  have hk (u : C(X,E)) (hu : u ∈ V) (x : X) : K u x = e.symm (u x) :=
    mkD_apply_of_continuous
      (e.symm.continuousOn.comp_continuous u.continuous (fun y => hu (mem_univ y)))
  have fu (g : C(X,G)) (hg : g ∈ U) : F g ∈ V := by
    intro x hx
    rw [hf g hg]
    exact e.map_source (hg hx)
  have kv (u : C(X,E)) (hu : u ∈ V) : K u ∈ U := by
    intro x hx
    rw [hk u hu]
    exact e.map_target (hu hx)
  let L : OpenPartialHomeomorph C(X,G) C(X,E) := {
    source := U
    target := V
    toFun := F
    invFun := K
    map_source' := fu
    map_target' := kv
    left_inv' := by
      intro g hg
      ext x
      rw [hk _ (fu g hg), hf _ hg, e.left_inv (hg (mem_univ x))]
    right_inv' := by
      intro u hu
      ext x
      rw [hf _ (kv u hu), hk _ hu, e.right_inv (hu (mem_univ x))]
    open_source := isOpen_setOfPred_mapsTo isCompact_univ e.open_source
    open_target := isOpen_setOfPred_mapsTo isCompact_univ e.open_target
    continuousOn_toFun := by
      refine continuousOn_mkD_of_uncurry (fun (g : C(X,G)) x => e (g x)) 0 ?_
      exact e.continuousOn.comp continuous_eval.continuousOn fun p hp => hp.1 hp.2
    continuousOn_invFun := by
      refine continuousOn_mkD_of_uncurry (fun (u : C(X,E)) x => e.symm (u x)) 1 ?_
      exact e.symm.continuousOn.comp continuous_eval.continuousOn fun p hp => hp.1 hp.2
  }
  let T := fun f : C(X,G) => (Homeomorph.mulLeft f⁻¹).transOpenPartialHomeomorph L
  have hT (f : C(X,G)) : f ∈ (T f).source := by
    change f⁻¹ * f ∈ U
    rw [inv_mul_cancel]
    intro x _
    exact mem_chart_source E (1 : G)
  refine ⟨⟨range T, T, hT, fun f => mem_range_self f⟩, ?_⟩
  intro f g
  change (f⁻¹ * g ∈ U ↔ _) ∧ (f⁻¹ * g ∈ U → ∀ x, F (f⁻¹ * g) x = _)
  exact ⟨⟨fun h x => h (mem_univ x), fun h x _ => h x⟩, hf _⟩
