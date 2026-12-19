import OMAStatements.S_mo_148611
import Mathlib.Tactic

open CategoryTheory OMA.S_mo_148611 Matrix

universe u v w

lemma W42_148611_eqToHom_val {G Q : Type u} [Group G] [CommGroup Q] {d : G →* Q}
    {x y : Transport d} (e : x = y) : (eqToHom e : x ⟶ y).val = 1 := by
  subst e
  rfl

lemma W42_148611_comp_val {G Q : Type u} [Group G] [CommGroup Q] {d : G →* Q}
    {x y z : Transport d} (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).val = g.val * f.val := rfl

lemma W42_148611_hom_ext {G Q : Type u} [Group G] [CommGroup Q] {d : G →* Q}
    {x y : Transport d} (f g : x ⟶ y) (h : f.val = g.val) : f = g := Subtype.ext h

lemma W42_148611_obj_ext {G Q : Type u} [Group G] [CommGroup Q] {d : G →* Q}
    (x y : Transport d) (h : x.unit = y.unit) : x = y := by
  cases x
  cases y
  cases h
  rfl

lemma W42_148611_single_eqToHom {M : Type u} [Monoid M] {x y : SingleObj M} (h : x = y) :
    (eqToHom h : x ⟶ y) = (1 : M) := by
  subst h
  rfl

lemma W42_148611_isEquiv (R : Type u) [CommRing R] (r : ℕ) :
    (includeSL R r).IsEquivalence := by
  have hfaith : (includeSL R r).Faithful := ⟨fun {X Y} f g h =>
    Matrix.SpecialLinearGroup.toGL_injective (congrArg Subtype.val h)⟩
  have hfull : (includeSL R r).Full := ⟨fun {X Y} g => by
    have hdet : GeneralLinearGroup.det g.val = 1 := by
      have := g.property
      simpa [includeSL] using this
    refine ⟨⟨g.val.val, ?_⟩, ?_⟩
    · have := congrArg Units.val hdet
      simpa using this
    · apply Subtype.ext
      apply Units.ext
      rfl⟩
  have hess : (includeSL R r).EssSurj := ⟨fun Y => by
    obtain ⟨M, hM⟩ := GeneralLinearGroup.det_surjective (n := Fin (r + 1)) (R := R) Y.unit
    let f : (includeSL R r).obj (SingleObj.star _) ⟶ Y := ⟨M, by
      show GeneralLinearGroup.det M * 1 = Y.unit
      rw [mul_one, hM]⟩
    exact ⟨SingleObj.star _, ⟨asIso f⟩⟩⟩
  exact ⟨hfaith, hfull, hess⟩

lemma W42_148611_bij (R : Type u) [CommRing R] (r n : ℕ) :
    Function.Bijective (fun s : ComposableArrows (Transport (det R r)) n =>
          ((s.obj 0).unit, s ⋙ Transport.project (det R r))) := by
  constructor
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, hP⟩ := h
    have hv : ∀ {i j : Fin (n + 1)} (f : i ⟶ j), (s.map f).val = (s'.map f).val := by
      intro i j f
      have := Functor.congr_hom hP f
      simp only [W42_148611_single_eqToHom, SingleObj.comp_as_mul, one_mul, mul_one] at this
      exact this
    have hobj : ∀ i, s.obj i = s'.obj i := by
      intro i
      have e1 := (s.map (homOfLE (Fin.zero_le i))).property
      have e2 := (s'.map (homOfLE (Fin.zero_le i))).property
      rw [hv, h0] at e1
      exact W42_148611_obj_ext _ _ (e1.symm.trans e2)
    refine CategoryTheory.Functor.ext hobj (fun i j f => ?_)
    apply W42_148611_hom_ext
    rw [W42_148611_comp_val, W42_148611_comp_val, W42_148611_eqToHom_val,
      W42_148611_eqToHom_val, one_mul, mul_one]
    exact hv f
  · rintro ⟨u, F⟩
    have hlab : ∀ {i j : Fin (n + 1)} (f : i ⟶ j),
        det R r (F.map (homOfLE (Fin.zero_le j))) =
          det R r (F.map f) * det R r (F.map (homOfLE (Fin.zero_le i))) := by
      intro i j f
      rw [show (homOfLE (Fin.zero_le j) : (0 : Fin (n + 1)) ⟶ j) =
        homOfLE (Fin.zero_le i) ≫ f from Subsingleton.elim _ _, F.map_comp,
        SingleObj.comp_as_mul, map_mul]
    let s : ComposableArrows (Transport (det R r)) n :=
      { obj := fun i => ⟨det R r (F.map (homOfLE (Fin.zero_le i))) * u⟩
        map := fun {i j} f => ⟨F.map f, by
          show det R r (F.map f) * (det R r (F.map (homOfLE (Fin.zero_le i))) * u) =
            det R r (F.map (homOfLE (Fin.zero_le j))) * u
          rw [hlab f, mul_assoc]⟩
        map_id := fun i => W42_148611_hom_ext _ _ (F.map_id i)
        map_comp := fun f g => W42_148611_hom_ext _ _ (F.map_comp f g) }
    refine ⟨s, ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · show det R r (F.map (homOfLE (Fin.zero_le (0 : Fin (n + 1))))) * u = u
      rw [show (homOfLE (Fin.zero_le (0 : Fin (n + 1))) : (0 : Fin (n + 1)) ⟶ 0) = 𝟙 0 from
        Subsingleton.elim _ _, F.map_id, SingleObj.id_as_one, map_one, one_mul]
    · apply CategoryTheory.Functor.ext (fun i => rfl)

theorem OMA.solution : type_of% @OMA.S_mo_148611.main := by
  refine ⟨fun R _ r => ⟨W42_148611_isEquiv R r, rfl, fun n => W42_148611_bij R r n, ?_, ?_,
    fun a => rfl⟩, fun r => ⟨?_, ?_⟩⟩
  · apply CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
    · show Transport.mk (x.unit * 1) = x
      rw [mul_one]
    · apply W42_148611_hom_ext
      rw [W42_148611_comp_val, W42_148611_comp_val, W42_148611_eqToHom_val,
        W42_148611_eqToHom_val, one_mul, mul_one]
      rfl
  · intro a b
    apply CategoryTheory.Functor.ext (fun x => ?_) (fun x y f => ?_)
    · show Transport.mk (x.unit * a * b) = Transport.mk (x.unit * (a * b))
      rw [mul_assoc]
    · apply W42_148611_hom_ext
      rw [W42_148611_comp_val, W42_148611_comp_val, W42_148611_eqToHom_val,
        W42_148611_eqToHom_val, one_mul, mul_one]
      rfl
  · intro R S f a
    apply CategoryTheory.Functor.ext (fun x => ?_) (fun x y g => ?_)
    · show Transport.mk (Units.map f.hom.toMonoidHom (x.unit * a)) =
        Transport.mk (Units.map f.hom.toMonoidHom x.unit * Units.map f.hom.toMonoidHom a)
      rw [map_mul]
    · apply W42_148611_hom_ext
      rw [W42_148611_comp_val, W42_148611_comp_val, W42_148611_eqToHom_val,
        W42_148611_eqToHom_val, one_mul, mul_one]
      rfl
  · intro C _ A D _ L hL
    have hiso := hL (affineCompare r) (fun c => W42_148611_isEquiv (A.obj c) r)
    refine ⟨asIso (L.map ((testNerve A).map (affineCompare r))), ?_⟩
    have hcomp : affineCompare r ≫ affineProject r = affineInclusion r := by
      apply NatTrans.ext
      funext R
      rw [NatTrans.comp_app]
      apply Cat.ext
      rfl
    rw [asIso_hom, ← L.map_comp, ← Functor.map_comp, hcomp]
