import OMAStatements.S_mo_351003_c2
import Mathlib

namespace MO351003
open CategoryTheory CategoryTheory.Limits OMA.S_mo_351003_c2
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {L : C ⥤ D} {R : D ⥤ C}

section pure
variable (F : C ⥤ C) (et : ∀ X, X ⟶ F.obj X) (mu : ∀ X, F.obj (F.obj X) ⟶ F.obj X)
  (en : ∀ {X Y : C} (f : X ⟶ Y), f ≫ et Y = et X ≫ F.map f)
  (mn : ∀ {X Y : C} (f : X ⟶ Y), F.map (F.map f) ≫ mu Y = mu X ≫ F.map f)
  (u : ∀ X, X ⟶ R.obj (L.obj X)) (v : ∀ Y, L.obj (R.obj Y) ⟶ Y)
  (un : ∀ {X Y : C} (f : X ⟶ Y), f ≫ u Y = u X ≫ R.map (L.map f))
  (vn : ∀ {X Y : D} (f : X ⟶ Y), L.map (R.map f) ≫ v Y = v X ≫ f)
  (t1 : ∀ X, L.map (u X) ≫ v (L.obj X) = 𝟙 _) (t2 : ∀ Y, u (R.obj Y) ≫ R.map (v Y) = 𝟙 _)
  (A : D → C) (a : ∀ Y, F.obj (A Y) ⟶ A Y) (g : ∀ {Y Z : D}, (Y ⟶ Z) → (A Y ⟶ A Z))
  (i : ∀ Y, A Y ⟶ R.obj Y) (i' : ∀ Y, R.obj Y ⟶ A Y)

include en mn un t2 in
lemma pure1 (gh : ∀ {Y Z : D} (f : Y ⟶ Z), F.map (g f) ≫ a Z = a Y ≫ g f)
    (au : ∀ Y, et (A Y) ≫ a Y = 𝟙 _) (am : ∀ Y, mu (A Y) ≫ a Y = F.map (a Y) ≫ a Y)
    (hi : ∀ Y, i Y ≫ i' Y = 𝟙 _) (hi' : ∀ Y, i' Y ≫ i Y = 𝟙 _)
    (inat : ∀ {Y Z : D} (f : Y ⟶ Z), g f ≫ i Z = i Y ≫ R.map f)
    (inat' : ∀ {Y Z : D} (f : Y ⟶ Z), R.map f ≫ i' Z = i' Y ≫ g f) :
    ∃ c : ∀ X, F.obj X ⟶ R.obj (L.obj X),
      (∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ c Y = c X ≫ R.map (L.map f)) ∧ (∀ X, et X ≫ c X = u X) ∧
      (∀ X, mu X ≫ c X = (F.map (c X) ≫ c (R.obj (L.obj X))) ≫ R.map (v (L.obj X))) ∧
      ∀ Y, F.map (i Y) ≫ c (R.obj Y) ≫ R.map (v Y) = a Y ≫ i Y := by
  let β : ∀ Y : D, F.obj (R.obj Y) ⟶ R.obj Y := fun Y => F.map (i' Y) ≫ a Y ≫ i Y
  have βn : ∀ {Y Z : D} (f : Y ⟶ Z), F.map (R.map f) ≫ β Z = β Y ≫ R.map f := fun {Y Z} f => by
    simp only [β, Category.assoc]
    rw [← F.map_comp_assoc, inat', F.map_comp_assoc, reassoc_of% (gh f), inat]
  have βu : ∀ Y, et (R.obj Y) ≫ β Y = 𝟙 _ := fun Y => by
    simp only [β]
    rw [← reassoc_of% (en (i' Y)), reassoc_of% (au Y), hi']
  have βa : ∀ Y, mu (R.obj Y) ≫ β Y = F.map (β Y) ≫ β Y := fun Y => by
    simp only [β]
    rw [← reassoc_of% (mn (i' Y)), reassoc_of% (am Y), F.map_comp, F.map_comp]
    simp only [Category.assoc]
    rw [← F.map_comp_assoc (i Y), hi, F.map_id, Category.id_comp]
  let c : ∀ X : C, F.obj X ⟶ R.obj (L.obj X) := fun X => F.map (u X) ≫ β (L.obj X)
  have ca : ∀ Y, c (R.obj Y) ≫ R.map (v Y) = β Y := fun Y => by
    simp only [c, Category.assoc]
    rw [← βn, ← F.map_comp_assoc, t2, F.map_id, Category.id_comp]
  refine ⟨c, fun {X Y} f => ?_, fun X => ?_, fun X => ?_, fun Y => ?_⟩
  · simp only [c, Category.assoc]
    rw [← F.map_comp_assoc, un, F.map_comp_assoc, βn]
  · simp only [c]; rw [← reassoc_of% (en (u X)), βu, Category.comp_id]
  · rw [Category.assoc, ca]
    simp only [c]; rw [← reassoc_of% (mn (u X)), βa, F.map_comp (F.map (u X)) (β (L.obj X)), Category.assoc]
  · rw [ca]; simp only [β]
    rw [← F.map_comp_assoc, hi, F.map_id, Category.id_comp]
end pure

section pure2
variable (F : D ⥤ D) (et : ∀ X, F.obj X ⟶ X) (mu : ∀ X, F.obj X ⟶ F.obj (F.obj X))
  (en : ∀ {X Y : D} (f : X ⟶ Y), F.map f ≫ et Y = et X ≫ f)
  (mn : ∀ {X Y : D} (f : X ⟶ Y), F.map f ≫ mu Y = mu X ≫ F.map (F.map f))
  (u : ∀ X, X ⟶ R.obj (L.obj X)) (v : ∀ Y, L.obj (R.obj Y) ⟶ Y)
  (vn : ∀ {X Y : D} (f : X ⟶ Y), L.map (R.map f) ≫ v Y = v X ≫ f)
  (t1 : ∀ X, L.map (u X) ≫ v (L.obj X) = 𝟙 _)
  (A : C → D) (a : ∀ Y, A Y ⟶ F.obj (A Y)) (g : ∀ {Y Z : C}, (Y ⟶ Z) → (A Y ⟶ A Z))
  (i : ∀ Y, A Y ⟶ L.obj Y) (i' : ∀ Y, L.obj Y ⟶ A Y)

include en mn vn t1 in
lemma pure2 (gh : ∀ {Y Z : C} (f : Y ⟶ Z), a Y ≫ F.map (g f) = g f ≫ a Z)
    (au : ∀ Y, a Y ≫ et (A Y) = 𝟙 _) (am : ∀ Y, a Y ≫ mu (A Y) = a Y ≫ F.map (a Y))
    (hi : ∀ Y, i Y ≫ i' Y = 𝟙 _) (hi' : ∀ Y, i' Y ≫ i Y = 𝟙 _)
    (inat : ∀ {Y Z : C} (f : Y ⟶ Z), g f ≫ i Z = i Y ≫ L.map f)
    (inat' : ∀ {Y Z : C} (f : Y ⟶ Z), L.map f ≫ i' Z = i' Y ≫ g f) :
    ∃ c : ∀ X, L.obj (R.obj X) ⟶ F.obj X,
      (∀ {X Y : D} (f : X ⟶ Y), L.map (R.map f) ≫ c Y = c X ≫ F.map f) ∧ (∀ X, c X ≫ et X = v X) ∧
      (∀ X, c X ≫ mu X = L.map (u (R.obj X)) ≫ c (L.obj (R.obj X)) ≫ F.map (c X)) ∧
      ∀ Y, a Y ≫ F.map (i Y) = i Y ≫ L.map (u Y) ≫ c (L.obj Y) := by
  let β : ∀ Y : C, L.obj Y ⟶ F.obj (L.obj Y) := fun Y => i' Y ≫ a Y ≫ F.map (i Y)
  have βn : ∀ {Y Z : C} (f : Y ⟶ Z), L.map f ≫ β Z = β Y ≫ F.map (L.map f) := fun {Y Z} f => by
    simp only [β, Category.assoc]
    rw [reassoc_of% (inat' f), ← reassoc_of% (gh f), ← F.map_comp, ← F.map_comp, inat]
  have βu : ∀ Y, β Y ≫ et (L.obj Y) = 𝟙 _ := fun Y => by
    simp only [β, Category.assoc]
    rw [en, reassoc_of% (au Y), hi']
  have βa : ∀ Y, β Y ≫ mu (L.obj Y) = β Y ≫ F.map (β Y) := fun Y => by
    simp only [β, Category.assoc]
    rw [mn, reassoc_of% (am Y), F.map_comp, F.map_comp, ← F.map_comp_assoc (i Y), hi, F.map_id, Category.id_comp]
  let c : ∀ X : D, L.obj (R.obj X) ⟶ F.obj X := fun X => β (R.obj X) ≫ F.map (v X)
  have ca : ∀ Y, L.map (u Y) ≫ c (L.obj Y) = β Y := fun Y => by
    simp only [c]
    rw [reassoc_of% (βn (u Y)), ← F.map_comp, t1, F.map_id, Category.comp_id]
  refine ⟨c, fun {X Y} f => ?_, fun X => ?_, fun X => ?_, fun Y => ?_⟩
  · simp only [c, Category.assoc]
    rw [reassoc_of% (βn (R.map f)), ← F.map_comp, ← F.map_comp, vn]
  · simp only [c, Category.assoc]; rw [en, reassoc_of% (βu (R.obj X))]
  · rw [reassoc_of% (ca (R.obj X))]
    simp only [c, Category.assoc]; rw [mn, reassoc_of% (βa (R.obj X)), F.map_comp (β (R.obj X)) (F.map (v X))]
  · rw [ca]; simp only [β]
    rw [reassoc_of% (hi Y)]
end pure2

section monad
variable (adj : L ⊣ R) {S : Monad C}

/-- pure form of a component -/
def cp (φ : S ⟶ adj.toMonad) (X : C) : S.obj X ⟶ R.obj (L.obj X) := φ.app X

lemma cp_nat (φ : S ⟶ adj.toMonad) {X Y : C} (f : X ⟶ Y) :
    S.map f ≫ cp adj φ Y = cp adj φ X ≫ R.map (L.map f) := φ.naturality f

lemma sem_a (φ : S ⟶ adj.toMonad) (X : D) :
    ((sem adj φ).obj X).a = cp adj φ (R.obj X) ≫ R.map (adj.counit.app X) := rfl

lemma cp_eq (φ : S ⟶ adj.toMonad) (X : C) :
    cp adj φ X = S.map (adj.unit.app X) ≫ cp adj φ (R.obj (L.obj X)) ≫ R.map (adj.counit.app (L.obj X)) := by
  rw [reassoc_of% (cp_nat adj φ (adj.unit.app X)), ← R.map_comp, adj.left_triangle_components, R.map_id, Category.comp_id]

/-- existence and uniqueness of the monad map -/
lemma ex1 (G : D ⥤ S.Algebra) (i : G ⋙ S.forget ≅ R) :
    ∃ φ : S ⟶ adj.toMonad, ∃ j : G ≅ sem adj φ, ∀ X, (j.hom.app X).f = i.hom.app X := by
  obtain ⟨c, cn, cu, cm, ca⟩ := pure1 (S : C ⥤ C) (fun X => S.η.app X) (fun X => S.μ.app X)
    (fun f => S.η.naturality f) (fun f => S.μ.naturality f) (L := L) (R := R) (fun X => adj.unit.app X) (fun X => adj.counit.app X)
    (fun f => adj.unit.naturality f) adj.right_triangle_components
    (fun Y => (G.obj Y).A) (fun Y => (G.obj Y).a) (fun f => (G.map f).f) (fun Y => i.hom.app Y) (fun Y => i.inv.app Y)
    (fun f => (G.map f).h) (fun Y => (G.obj Y).unit) (fun Y => (G.obj Y).assoc)
    (fun Y => i.hom_inv_id_app Y) (fun Y => i.inv_hom_id_app Y) (fun f => i.hom.naturality f) (fun f => i.inv.naturality f)
  let φ : S ⟶ adj.toMonad :=
    { app := c
      naturality := fun X Y f => cn f
      app_η := cu
      app_μ := cm }
  refine ⟨φ, NatIso.ofComponents (fun X => Monad.Algebra.isoMk (i.app X) (ca X)) ?_, fun X => rfl⟩
  intro X Y f
  apply Monad.Algebra.Hom.ext
  exact i.hom.naturality f

lemma uq1 (φ φ' : S ⟶ adj.toMonad) (j : sem adj φ ≅ sem adj φ') (h : ∀ X, (j.hom.app X).f = 𝟙 (R.obj X)) : φ = φ' := by
  have : ∀ X, cp adj φ X = cp adj φ' X := fun X => by
    have a := (j.hom.app (L.obj X)).h
    rw [h, sem_a, sem_a] at a
    have a' : S.map (𝟙 (R.obj (L.obj X))) ≫ cp adj φ' (R.obj (L.obj X)) ≫ R.map (adj.counit.app (L.obj X)) =
      (cp adj φ (R.obj (L.obj X)) ≫ R.map (adj.counit.app (L.obj X))) ≫ 𝟙 (R.obj (L.obj X)) := a
    rw [S.map_id, Category.id_comp] at a'
    rw [cp_eq, cp_eq adj φ', a'.trans (Category.comp_id _)]
  apply MonadHom.ext
  funext X
  exact this X

lemma hlp {X Y Z W : C} {p : X ⟶ Z} {a : X ⟶ Y} {b : Y ⟶ Z} {q : Z ⟶ W} {r : X ⟶ W} (h : p = a ≫ b) (h' : p ≫ q = r) :
    r = a ≫ b ≫ q := by rw [← h', h, Category.assoc]

lemma hlp2 {X Y Z Z' W : C} {p : X ⟶ Z} {a : X ⟶ Y} {b : Y ⟶ Z} {q : Z ⟶ W} {t : X ⟶ W} {b' : Y ⟶ Z'} {q' : Z' ⟶ W}
    {e : Z ⟶ Z'} (h : p = a ≫ b) (h1 : t = a ≫ b ≫ q) (h2 : t = a ≫ b' ≫ q') (u : b ≫ e = b') : p ≫ e ≫ q' = p ≫ q := by
  rw [h, Category.assoc, Category.assoc, ← h1, h2, ← u, Category.assoc]

lemma hlp3 {X Y Z Z' W W' : C} {p : X ⟶ Z} {a : X ⟶ Y} {b : Y ⟶ Z} {m : Z ⟶ Z'} {r : Z' ⟶ W} {t : X ⟶ W}
    {r' : Z ⟶ W'} {q : W' ⟶ W} (h : p = a ≫ b) (h1 : p ≫ m ≫ r = t) (h2 : m ≫ r = r' ≫ q) : t = a ≫ (b ≫ r') ≫ q := by
  rw [← h1, h2, h]; simp only [Category.assoc]

lemma hlp4 {X Y Z W : C} {t : X ⟶ W} {a : X ⟶ Y} {b c : Y ⟶ Z} {q : Z ⟶ W} {f : Z ⟶ Z} {f' : W ⟶ W}
    (h1 : t = a ≫ b ≫ q) (h2 : t = a ≫ c ≫ q) (h3 : b ≫ f = c) (h4 : q ≫ f' = f ≫ q) : t ≫ f' = t := by
  conv_rhs => rw [h2, ← h3]
  rw [h1]; simp only [Category.assoc]; rw [h4]

lemma hlp5 {X Y : C} {a : X ⟶ Y} {b : Y ⟶ X} {f : X ⟶ X} {f' : Y ⟶ Y} (h : a ≫ b = 𝟙 X) (h1 : a ≫ f' = a)
    (h2 : b ≫ f = f' ≫ b) : f = 𝟙 X := by
  rw [← Category.id_comp f, ← h, Category.assoc, h2, ← Category.assoc, h1]

lemma cu {K : S.Algebra ⥤ D} {G : D ⥤ S.Algebra} (k : K ⊣ G) (X : C) :
    (S.adj.comp k).unit.app X = S.η.app X ≫ (k.unit.app (S.free.obj X)).f := by
  rw [Adjunction.comp_unit_app]
  have : S.adj.unit.app X = S.η.app X := by simp; rfl
  exact congrArg (· ≫ (k.unit.app (S.free.obj X)).f) this

lemma compat_of (φ : S ⟶ adj.toMonad) {K : S.Algebra ⥤ D} (k : K ⊣ sem adj φ) :
    ∃ i : S.free ⋙ K ≅ L, Compat adj φ i k := by
  let a1 : S.free ⋙ K ⊣ R := S.adj.comp k
  refine ⟨a1.leftAdjointUniq adj, fun X => ?_⟩
  have h := Adjunction.unit_leftAdjointUniq_hom_app a1 adj X
  have a1u : a1.unit.app X = S.η.app X ≫ (k.unit.app (S.free.obj X)).f := cu k X
  exact hlp a1u h

lemma partA (φ : S ⟶ adj.toMonad) (K K' : S.Algebra ⥤ D) (i : S.free ⋙ K ≅ L) (i' : S.free ⋙ K' ≅ L)
    (k : K ⊣ sem adj φ) (k' : K' ⊣ sem adj φ) (h : Compat adj φ i k) (h' : Compat adj φ i' k') :
    ∃ e : K ≅ K', ∀ X, e.hom.app (S.free.obj X) ≫ i'.hom.app X = i.hom.app X := by
  refine ⟨k.leftAdjointUniq k', fun X => ?_⟩
  have u := Adjunction.unit_leftAdjointUniq_hom_app k k' (S.free.obj X)
  have u' := congrArg Monad.Algebra.Hom.f u
  have u'' : (k.unit.app (S.free.obj X)).f ≫ R.map ((k.leftAdjointUniq k').hom.app (S.free.obj X)) =
    (k'.unit.app (S.free.obj X)).f := u'
  let a1 : S.free ⋙ K ⊣ R := S.adj.comp k
  have a1u : a1.unit.app X = S.η.app X ≫ (k.unit.app (S.free.obj X)).f := cu k X
  apply (a1.homEquiv _ _).injective
  rw [a1.homEquiv_unit, a1.homEquiv_unit, a1u, R.map_comp]
  rw [← a1u]
  exact hlp2 a1u (h X) (h' X) u''

lemma partB (K : S.Algebra ⥤ D) (i : S.free ⋙ K ≅ L) (hK : K.IsLeftAdjoint) :
    ∃! φ : S ⟶ adj.toMonad, ∃ k : K ⊣ sem adj φ, Compat adj φ i k := by
  let k0 := Adjunction.ofIsLeftAdjoint K
  let G := Functor.rightAdjoint K
  let a1 : S.free ⋙ K ⊣ G ⋙ S.forget := S.adj.comp k0
  have a1u : ∀ X, a1.unit.app X = S.η.app X ≫ (k0.unit.app (S.free.obj X)).f := fun X => cu k0 X
  let a2 : L ⊣ G ⋙ S.forget := a1.ofNatIsoLeft i
  let r : G ⋙ S.forget ≅ R := a2.rightAdjointUniq adj
  have hr : ∀ X, a1.unit.app X ≫ (G.map (i.hom.app X)).f ≫ r.hom.app (L.obj X) = adj.unit.app X := fun X => by
    have h := Adjunction.unit_rightAdjointUniq_hom_app a2 adj X
    have e : a2.unit.app X = a1.unit.app X ≫ (G.map (i.hom.app X)).f := rfl
    exact (Category.assoc (a1.unit.app X) (G.map (i.hom.app X)).f (r.hom.app (L.obj X))).symm.trans
      ((congrArg (· ≫ r.hom.app (L.obj X)) e.symm).trans h)
  have rn : ∀ {Y Z : D} (f : Y ⟶ Z), (G.map f).f ≫ r.hom.app Z = r.hom.app Y ≫ R.map f := fun f => r.hom.naturality f
  obtain ⟨φ, j, hj⟩ := ex1 adj G r
  refine ⟨φ, ⟨k0.ofNatIsoRight j, fun X => ?_⟩, ?_⟩
  · have : ((k0.ofNatIsoRight j).unit.app (S.free.obj X)).f =
        (k0.unit.app (S.free.obj X)).f ≫ r.hom.app (K.obj (S.free.obj X)) := by
      rw [← hj]; rfl
    rw [this]; exact hlp3 (a1u X) (hr X) (rn (i.hom.app X))
  · rintro φ' ⟨k', h'⟩
    obtain ⟨k, h⟩ : ∃ k : K ⊣ sem adj φ, Compat adj φ i k := ⟨k0.ofNatIsoRight j, fun X => by
      have : ((k0.ofNatIsoRight j).unit.app (S.free.obj X)).f =
        (k0.unit.app (S.free.obj X)).f ≫ r.hom.app (K.obj (S.free.obj X)) := by
        rw [← hj]; rfl
      rw [this]; exact hlp3 (a1u X) (hr X) (rn (i.hom.app X))⟩
    let e := k'.rightAdjointUniq k
    refine uq1 adj φ' φ e fun X => ?_
    let f : ∀ X, R.obj X ⟶ R.obj X := fun X => (e.hom.app X).f
    have fn : ∀ {Y Z : D} (g : Y ⟶ Z), R.map g ≫ f Z = f Y ≫ R.map g := fun g =>
      congrArg Monad.Algebra.Hom.f (e.hom.naturality g)
    have fu : ∀ Z, adj.unit.app Z ≫ f (L.obj Z) = adj.unit.app Z := fun Z => by
      have u := congrArg Monad.Algebra.Hom.f (Adjunction.unit_rightAdjointUniq_hom_app k' k (S.free.obj Z))
      have u' : (k'.unit.app (S.free.obj Z)).f ≫ f (K.obj (S.free.obj Z)) = (k.unit.app (S.free.obj Z)).f := u
      exact hlp4 (h' Z) (h Z) u' (fn (i.hom.app Z))
    change f X = 𝟙 _
    have t := adj.right_triangle_components X
    exact hlp5 t (fu (R.obj X)) (fn (adj.counit.app X))

end monad

section comonad
variable (adj : L ⊣ R) {S : Comonad D}

def dp (ψ : adj.toComonad ⟶ S) (X : D) : L.obj (R.obj X) ⟶ S.obj X := ψ.app X

lemma dp_nat (ψ : adj.toComonad ⟶ S) {X Y : D} (f : X ⟶ Y) :
    L.map (R.map f) ≫ dp adj ψ Y = dp adj ψ X ≫ S.map f := ψ.naturality f

lemma dp_eq (ψ : adj.toComonad ⟶ S) (X : D) :
    dp adj ψ X = (L.map (adj.unit.app (R.obj X)) ≫ dp adj ψ (L.obj (R.obj X))) ≫ S.map (adj.counit.app X) := by
  rw [Category.assoc, ← dp_nat, ← L.map_comp_assoc, adj.right_triangle_components]
  exact ((congrArg (· ≫ dp adj ψ X) (L.map_id (R.obj X))).trans (Category.id_comp _)).symm

lemma uq2 (ψ ψ' : adj.toComonad ⟶ S) (j : cosem adj ψ ≅ cosem adj ψ') (h : ∀ X, (j.hom.app X).f = 𝟙 (L.obj X)) :
    ψ = ψ' := by
  have : ∀ X, dp adj ψ X = dp adj ψ' X := fun X => by
    have a := (j.hom.app (R.obj X)).h
    rw [h] at a
    have a' : (L.map (adj.unit.app (R.obj X)) ≫ dp adj ψ (L.obj (R.obj X))) ≫ S.map (𝟙 (L.obj (R.obj X))) =
      𝟙 (L.obj (R.obj X)) ≫ L.map (adj.unit.app (R.obj X)) ≫ dp adj ψ' (L.obj (R.obj X)) := a
    have a'' := (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (S.map_id _).symm).trans (a'.trans (Category.id_comp _)))
    rw [dp_eq, dp_eq adj ψ', a'']
  apply ComonadHom.ext
  funext X
  exact this X

lemma ex2 (G : C ⥤ S.Coalgebra) (i : G ⋙ S.forget ≅ L) :
    ∃ ψ : adj.toComonad ⟶ S, ∃ j : G ≅ cosem adj ψ, ∀ X, (j.hom.app X).f = i.hom.app X := by
  obtain ⟨c, cn, cu, cm, ca⟩ := pure2 (S : D ⥤ D) (fun X => S.ε.app X) (fun X => S.δ.app X)
    (fun f => S.ε.naturality f) (fun f => S.δ.naturality f) (L := L) (R := R) (fun X => adj.unit.app X) (fun X => adj.counit.app X)
    (fun f => adj.counit.naturality f) adj.left_triangle_components
    (fun Y => (G.obj Y).A) (fun Y => (G.obj Y).a) (fun f => (G.map f).f) (fun Y => i.hom.app Y) (fun Y => i.inv.app Y)
    (fun f => (G.map f).h) (fun Y => (G.obj Y).counit) (fun Y => (G.obj Y).coassoc)
    (fun Y => i.hom_inv_id_app Y) (fun Y => i.inv_hom_id_app Y) (fun f => i.hom.naturality f) (fun f => i.inv.naturality f)
  let ψ : adj.toComonad ⟶ S :=
    { app := c
      naturality := fun X Y f => cn f
      app_ε := cu
      app_δ := cm }
  refine ⟨ψ, NatIso.ofComponents (fun X => Comonad.Coalgebra.isoMk (i.app X) (ca X)) ?_, fun X => rfl⟩
  intro X Y f
  apply Comonad.Coalgebra.Hom.ext
  exact i.hom.naturality f

end comonad
end MO351003

open CategoryTheory CategoryTheory.Limits MO351003 OMA.S_mo_351003_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_351003_c2.main := by
  intro C D _ _ L R adj
  refine ⟨fun S => ⟨fun φ => ?_, fun K i hK => partB adj K i hK⟩, fun S => ⟨fun ψ => rfl, fun K i => ?_⟩⟩
  · have h1 : (sem adj φ ⋙ S.forget).IsRightAdjoint := adj.isRightAdjoint
    have h2 : (sem adj φ).IsRightAdjoint := isRightAdjoint_triangle_lift_monadic S.forget
    let k := Adjunction.ofIsRightAdjoint (sem adj φ)
    obtain ⟨i, hi⟩ := compat_of adj φ k
    exact ⟨_, i, k, hi, fun K' i' k' h' => partA adj φ _ K' i i' k k' hi h'⟩
  · obtain ⟨ψ, j, hj⟩ := ex2 adj K i
    refine ⟨ψ, ⟨j, hj⟩, ?_⟩
    rintro ψ' ⟨j', hj'⟩
    refine uq2 adj ψ' ψ (j'.symm ≪≫ j) fun X => ?_
    have e1 : (j'.inv.app X).f ≫ (j'.hom.app X).f = 𝟙 (L.obj X) := congrArg Comonad.Coalgebra.Hom.f (j'.inv_hom_id_app X)
    have e2 : ((j'.symm ≪≫ j).hom.app X).f = (j'.inv.app X).f ≫ (j.hom.app X).f := rfl
    have e3 : (j.hom.app X).f = (j'.hom.app X).f := (hj X).trans (hj' X).symm
    exact e2.trans ((congrArg (fun z => (j'.inv.app X).f ≫ z) e3).trans e1)
