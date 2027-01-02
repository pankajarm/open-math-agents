import OMAStatements.S_mo_477361_c2

open CategoryTheory OMA.S_mo_477361_c2

variable {A B : Type} [SmallCategory A] [SmallCategory B]
variable (P : Pro A B) (f : A) (g : B)

private def composite (z : Term P f g) := P.post z.r (P.pre z.l z.t)

private lemma dinatural (x y : Term P f g) (h : Rel P f g x y) :
    composite P f g x = composite P f g y := by
  cases h with
  | square t t' u v e r l =>
    change P.post (u ≫ r) (P.pre l t) = P.post r (P.pre (l ≫ v) t')
    rw [P.post_comp, ← P.commute, e, P.pre_comp]

private def descend : Coend P f g → P.elt g f :=
  Quot.lift (composite P f g) (dinatural P f g)

private def canonical (y : P.elt g f) : Coend P f g :=
  pack P f g ⟨f,g,y,𝟙 f,𝟙 g⟩

private lemma reduce (z : Term P f g) :
    canonical P f g (composite P f g z) = pack P f g z := by
  rcases z with ⟨a,b,t,r,l⟩
  let h : Term P f g := ⟨a,g,P.pre l t,r,𝟙 g⟩
  have first : pack P f g h = pack P f g ⟨a,b,t,r,l⟩ := by
    have e := Rel.square (P := P) (f := f) (g := g) (P.pre l t) t (𝟙 a) l (P.post_id _) r (𝟙 g)
    rw [Category.id_comp, Category.id_comp] at e
    exact Quot.sound e
  have second : pack P f g h = canonical P f g (P.post r (P.pre l t)) := by
    have e := Rel.square (P := P) (f := f) (g := g) (P.pre l t) (P.post r (P.pre l t))
      r (𝟙 g) (P.pre_id _).symm (𝟙 f) (𝟙 g)
    rw [Category.comp_id, Category.comp_id] at e
    exact Quot.sound e
  exact second.symm.trans first

private def comparison : Coend P f g ≃ P.elt g f where
  toFun := descend P f g
  invFun := canonical P f g
  left_inv z := by
    induction z using Quot.inductionOn with
    | _ x => exact reduce P f g x
  right_inv y := by
    change P.post (𝟙 f) (P.pre (𝟙 g) y) = y
    rw [P.post_id, P.pre_id]

theorem OMA.solution : type_of% @OMA.S_mo_477361_c2.main := by
  intro A B _ _ P
  refine ⟨comparison P, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro f g f' g' u v z
  change P.post (z.r ≫ u) (P.pre (v ≫ z.l) z.t) =
    P.post u (P.pre v (P.post z.r (P.pre z.l z.t)))
  rw [P.post_comp, P.pre_comp, P.commute]





