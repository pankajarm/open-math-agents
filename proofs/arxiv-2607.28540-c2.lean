import OMAStatements.S_arxiv_2607_28540_c2

open OMA.S_arxiv_2607_28540_c2

private theorem invUnit (Y : Groupoid) (z : Y.obj) : Y.inv (Y.unit z) = Y.unit z := by
  exact (Y.left _).symm.trans (Y.cancel _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28540_c2.main := by
  intro X a P
  refine ⟨⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩, ?_, ?_, ?_⟩
  · exact fun _ _ => ⟨fun _ _ h => h, fun f => ⟨f,rfl⟩⟩
  · intro y
    change Option X.obj at y
    exact ⟨y.getD a, ⟨X.unit _⟩⟩
  intro Y q F hF b e
  let φ := extendObj q b
  let edge : ∀ x : Option X.obj, Y.hom (q (x.getD a)) (φ x)
    | none => e
    | some u => Y.unit (q u)
  let H : Arrows P Y φ := fun x y f =>
    Y.mul (Y.inv (edge x)) (Y.mul (F _ _ f) (edge y))
  refine ⟨H, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    unfold H
    change Y.mul _ (Y.mul (F _ _ (X.unit _)) _) = _
    rw [hF.1, Y.left, Y.back]
  · intro x y z f g
    unfold H
    change Y.mul _ (Y.mul (F _ _ (X.mul f g)) _) = _
    rw [hF.2 (x.getD a) (y.getD a) (z.getD a) f g, Y.assoc (Y.inv (edge x)), Y.assoc (F _ _ f), Y.assoc (F _ _ f),
      ← Y.assoc (edge y), Y.cancel, Y.left]
  · intro x y f
    change Y.mul (Y.inv (Y.unit (q x))) (Y.mul (F x y f) (Y.unit (q y))) = _
    rw [invUnit, Y.left, Y.right]
  · change Y.mul (Y.inv (Y.unit (q a))) (Y.mul (F a a (X.unit a)) e) = _
    rw [invUnit, hF.1, Y.left, Y.left]
  · change Y.mul (Y.inv e) (Y.mul (F a a (X.unit a)) (Y.unit (q a))) = _
    rw [hF.1, Y.left, Y.right]
  · rintro J ⟨hJ, old, out, inn⟩
    have toOld (x : Option X.obj) :
        J x (some (x.getD a)) (X.unit _) = Y.inv (edge x) := by
      cases x with
      | none => exact inn
      | some z => exact (old z z _).trans ((hF.1 z).trans (invUnit _ _).symm)
    have fromOld (y : Option X.obj) :
        J (some (y.getD a)) y (X.unit _) = edge y := by
      cases y with
      | none => exact out
      | some z => exact (old z z _).trans (hF.1 z)
    funext x y f
    have split : f = P.mul (x := x) (y := some (x.getD a)) (z := y) (X.unit _)
        (P.mul (y := some (y.getD a)) f (X.unit _)) := by
      change f = X.mul (X.unit _) (X.mul f (X.unit _))
      exact ((X.left _).trans (X.right f)).symm
    apply (congrArg (J x y) split).trans
    rw [hJ.2 x (some (x.getD a)) y, hJ.2 (some (x.getD a)) (some (y.getD a)) y,
      toOld, fromOld, old]
    rfl
