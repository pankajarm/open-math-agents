import OMAStatements.S_arxiv_2607_25760_c2

open OMA.S_arxiv_2607_25760_c2

private theorem marginal {R : Type} [CommRing R] (a b c : R) (X Y : Mat R) :
    jacDet a b c X Y 0 0 1 =
      -(2*(a+b+c+2))*det X Y 0 0 1 + b*(Y false false + Y true true) ∧
    jacDet a b c X Y 1 (-1) 0 =
      -(2*(a+b+c+2))*det X Y 1 (-1) 0 + (b+c+1)*(2-X false false-X true true) ∧
    jacDet a b c X Y 1 (-1) (-1) =
      -(2*(a+b+c+2))*det X Y 1 (-1) (-1) +
        c*(2-X false false-X true true-(Y false false + Y true true)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [jacDet, jacProd, det, entry, delta] <;> grind

private theorem combineCancel {R : Type} [CommRing R] (b c e y z w u v : R) :
    combine b c (e*y+b*u) (e*z+(b+c+1)*v) (e*w+c*(v-u)) = e*combine b c y z w := by
  unfold combine
  grind

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25760_c2.main := by
  intro R _ a b c
  constructor
  · intro x y
    unfold p₂ p₁ combine
    grind
  · intro X Y
    obtain ⟨hy, hz, hw⟩ := marginal a b c X Y
    dsimp only
    rw [hy, hz, hw]
    exact combineCancel _ _ _ _ _ _ _ _
