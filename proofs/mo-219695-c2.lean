import OMAStatements.S_mo_219695_c2

open OMA.S_mo_219695_c2 Topology

theorem OMA.solution : type_of% @OMA.S_mo_219695_c2.main := by
  intro E _ _ X Y _ _ _ _ _ _ _ T
  have necessary : factors E T → tests E T := by
    rintro ⟨Z, _, _, _, A, B, rfl, hZ⟩ S
    obtain ⟨K,hK,hV⟩ := hZ (S.comp B)
    have h := A.continuous.tendsto 0
    rw [map_zero] at h
    exact ⟨K,hK,h hV⟩
  let A : X →L[ℝ] T.range := T.rangeRestrict
  let B : T.range →L[ℝ] Y := T.range.subtypeL
  have projected (P : Y →L[ℝ] T.range) (hp : ∀ z : T.range, P z.val = z)
      (ho : ∀ V ∈ 𝓝 (0 : X), A '' V ∈ 𝓝 (0 : T.range)) : criterion E T := by
    have closed : IsClosed (T.range : Set Y) := by
      have he : (T.range : Set Y) = {y | B (P y) = y} := by
        ext y
        constructor
        · intro hy
          exact congrArg B (hp ⟨y,hy⟩)
        · intro hy
          change B (P y) = y at hy
          exact hy ▸ (show B (P y) ∈ (T.range : Set Y) from (P y).property)
      rw [he]
      exact isClosed_eq (B.continuous.comp P.continuous) continuous_id
    have liftTest : tests E T → ∀ R : T.range →L[ℝ] E, compactMap R := by
      intro test R
      obtain ⟨K,hK,hV⟩ := test (R.comp P)
      refine ⟨K,hK,Filter.mem_of_superset (ho _ hV) ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      change R (A x) ∈ K
      rw [← hp (A x)]
      exact hx
    have throughRange : (∀ R : T.range →L[ℝ] E, compactMap R) → factors E T := by
      intro h
      exact ⟨T.range, inferInstance, inferInstance, IsClosed.completeSpace_coe (hs := closed),
        A, B, rfl, h⟩
    exact ⟨closed, ⟨necessary, fun h => throughRange (liftTest h)⟩,
      ⟨liftTest, fun h => necessary (throughRange h)⟩⟩
  refine ⟨necessary,projected,?_⟩
  intro U hU
  have fixed (z : T.range) : A (U z.val) = z := by
    apply Subtype.ext
    change T (U z.val) = z.val
    obtain ⟨x,hx⟩ := z.property
    change T x = z.val at hx
    rw [← hx]
    exact hU x
  apply projected (A.comp U) fixed
  intro V hV
  have h := (U.comp B).continuous.tendsto 0
  rw [map_zero] at h
  exact Filter.mem_of_superset (h hV) (fun z hz => ⟨U z.val,hz,fixed z⟩)
