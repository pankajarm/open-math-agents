import OMAStatements.S_mo_268068

open CategoryTheory

namespace W47_268068

universe u v w x y

/-- The cospan shape `l → o ← r`. -/
inductive JJ : Type u
  | l | r | o

def JR (a b : JJ.{u}) : Prop := a = b ∨ b = JJ.o

lemma JR_trans {a b c : JJ.{u}} (h1 : JR a b) (h2 : JR b c) : JR a c := by
  rcases h1 with rfl | rfl
  · exact h2
  · rcases h2 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr rfl

instance JJcat : SmallCategory JJ.{u} where
  Hom a b := ULift.{u} (PLift (JR a b))
  id a := ⟨⟨Or.inl rfl⟩⟩
  comp f g := ⟨⟨JR_trans f.down.down g.down.down⟩⟩

/-- The two-element chain `lo < hi`. -/
inductive DD : Type x
  | lo | hi

def DLe : DD.{x} → DD.{x} → Prop
  | DD.lo, _ => True
  | DD.hi, DD.hi => True
  | DD.hi, DD.lo => False

lemma DLe_trans : ∀ {a b c : DD.{x}}, DLe a b → DLe b c → DLe a c
  | DD.lo, _, _, _, _ => trivial
  | DD.hi, DD.hi, DD.hi, _, _ => trivial
  | DD.hi, DD.lo, _, h, _ => h.elim
  | DD.hi, DD.hi, DD.lo, _, h => h.elim

lemma DLe_refl : ∀ a : DD.{x}, DLe a a
  | DD.lo => trivial
  | DD.hi => trivial

lemma DLe_hi : ∀ a : DD.{x}, DLe a DD.hi
  | DD.lo => trivial
  | DD.hi => trivial

lemma DLe_hi_left : ∀ a : DD.{x}, DLe DD.hi a → a = DD.hi
  | DD.lo, h => h.elim
  | DD.hi, _ => rfl

instance DDcat : Category.{y} DD.{x} where
  Hom a b := ULift.{y} (PLift (DLe a b))
  id a := ⟨⟨DLe_refl a⟩⟩
  comp f g := ⟨⟨DLe_trans f.down.down g.down.down⟩⟩

/-- A one-object category. -/
inductive PP : Type w
  | pt

instance PPcat : Category.{v} PP.{w} where
  Hom _ _ := PUnit.{v+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def CC : JJ.{u} ⥤ Cat.{v, w} := (Functor.const JJ.{u}).obj (Cat.of PP.{w})

def mkG (val : JJ.{u} → DD.{x}) (hval : ∀ a b, JR a b → DLe (val a) (val b)) :
    Grothendieck CC.{u, v, w} ⥤ DD.{x} where
  obj P := val P.base
  map f := ⟨⟨hval _ _ f.base.down.down⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def mkS (val : JJ.{u} → DD.{x}) (hval : ∀ a b, JR a b → DLe (val b) (val a)) :
    OMA.S_mo_268068.SectionFamily CC.{u, v, w} DD.{x} where
  fib j := (Functor.const _).obj (val j)
  hom f := { app := fun _ => ⟨⟨hval _ _ f.down.down⟩⟩, naturality := fun _ _ _ => rfl }
  hom_id _ := NatTrans.ext (funext fun _ => rfl)
  hom_comp _ _ _ _ _ := NatTrans.ext (funext fun _ => rfl)

def QQ (A : Type*) [Category A] : Prop :=
  ∃ X : A, (∃ Z : A, IsEmpty (Z ⟶ X)) ∧
    ∀ Y : A, (∀ W : A, Nonempty (W ⟶ Y)) ∨ Nonempty (Y ⟶ X)

lemma QQ_transfer {A : Type*} {B : Type*} [Category A] [Category B] (e : A ≌ B)
    (h : QQ B) : QQ A := by
  obtain ⟨X, ⟨Z, hZ⟩, H⟩ := h
  refine ⟨e.inverse.obj X, ⟨e.inverse.obj Z, ⟨fun g => hZ.false
    (e.counitInv.app Z ≫ e.functor.map g ≫ e.counit.app X)⟩⟩, fun Y => ?_⟩
  rcases H (e.functor.obj Y) with h1 | h2
  · left
    intro W
    obtain ⟨g⟩ := h1 (e.functor.obj W)
    exact ⟨e.unit.app W ≫ e.inverse.map g ≫ e.unitInv.app Y⟩
  · right
    obtain ⟨g⟩ := h2
    exact ⟨e.unit.app Y ≫ e.inverse.map g⟩

def valX : JJ.{u} → DD.{x}
  | JJ.l => DD.hi
  | JJ.r => DD.hi
  | JJ.o => DD.lo

lemma valX_anti (a b : JJ.{u}) (h : JR a b) : DLe (valX.{u, x} b) (valX a) := by
  rcases h with rfl | rfl
  · exact DLe_refl _
  · cases a <;> trivial

lemma QQ_S : QQ (OMA.S_mo_268068.SectionFamily CC.{u, v, w} DD.{x}) := by
  refine ⟨mkS valX valX_anti, ⟨mkS (fun _ => DD.hi) (fun _ _ _ => trivial), ⟨fun g => ?_⟩⟩,
    fun Y => ?_⟩
  · have g' : OMA.S_mo_268068.SectionHom _ _ := g
    exact ((g'.app JJ.o).app PP.pt).down.down
  · cases hY : (Y.fib JJ.o).obj PP.pt
    · right
      refine ⟨(⟨fun j => { app := fun c => ⟨⟨?_⟩⟩, naturality := fun _ _ _ => rfl },
        fun f => NatTrans.ext (funext fun _ => rfl)⟩ :
          OMA.S_mo_268068.SectionHom Y (mkS valX valX_anti))⟩
      cases j
      · exact DLe_hi _
      · exact DLe_hi _
      · cases c
        change DLe ((Y.fib JJ.o).obj PP.pt) DD.lo
        rw [hY]
        exact trivial
    · left
      have hall : ∀ (j : JJ.{u}) (c : PP.{w}), (Y.fib j).obj c = DD.hi := by
        intro j c
        cases c
        cases j
        · have := ((Y.hom (show JJ.l ⟶ JJ.o from ⟨⟨Or.inr rfl⟩⟩)).app PP.pt).down.down
          change DLe ((Y.fib JJ.o).obj PP.pt) _ at this
          rw [hY] at this
          exact DLe_hi_left _ this
        · have := ((Y.hom (show JJ.r ⟶ JJ.o from ⟨⟨Or.inr rfl⟩⟩)).app PP.pt).down.down
          change DLe ((Y.fib JJ.o).obj PP.pt) _ at this
          rw [hY] at this
          exact DLe_hi_left _ this
        · exact hY
      intro W
      refine ⟨(⟨fun j => { app := fun c => ⟨⟨?_⟩⟩, naturality := fun _ _ _ => rfl },
        fun f => NatTrans.ext (funext fun _ => rfl)⟩ : OMA.S_mo_268068.SectionHom W Y)⟩
      rw [hall j c]
      exact DLe_hi _

def val1 : JJ.{u} → DD.{x}
  | JJ.l => DD.hi
  | JJ.r => DD.lo
  | JJ.o => DD.hi

def val2 : JJ.{u} → DD.{x}
  | JJ.l => DD.lo
  | JJ.r => DD.hi
  | JJ.o => DD.hi

lemma val1_mono (a b : JJ.{u}) (h : JR a b) : DLe (val1.{u, x} a) (val1 b) := by
  rcases h with rfl | rfl
  · exact DLe_refl _
  · cases a <;> trivial

lemma val2_mono (a b : JJ.{u}) (h : JR a b) : DLe (val2.{u, x} a) (val2 b) := by
  rcases h with rfl | rfl
  · exact DLe_refl _
  · cases a <;> trivial

lemma not_QQ_G : ¬ QQ (Grothendieck CC.{u, v, w} ⥤ DD.{x}) := by
  rintro ⟨X, ⟨Z, hZ⟩, H⟩
  let T := mkG.{u, v, w, x} (fun _ => DD.hi) (fun _ _ _ => trivial)
  have h1 : Nonempty (mkG val1 val1_mono ⟶ X) := (H _).resolve_left fun h => by
    obtain ⟨g⟩ := h T
    exact (g.app ⟨JJ.r, PP.pt⟩).down.down
  have h2 : Nonempty (mkG val2 val2_mono ⟶ X) := (H _).resolve_left fun h => by
    obtain ⟨g⟩ := h T
    exact (g.app ⟨JJ.l, PP.pt⟩).down.down
  obtain ⟨g1⟩ := h1
  obtain ⟨g2⟩ := h2
  have hX : ∀ P, X.obj P = DD.hi := by
    intro P
    obtain ⟨j, c⟩ := P
    cases j
    · exact DLe_hi_left _ (g1.app ⟨JJ.l, c⟩).down.down
    · exact DLe_hi_left _ (g2.app ⟨JJ.r, c⟩).down.down
    · exact DLe_hi_left _ (g1.app ⟨JJ.o, c⟩).down.down
  have hle : ∀ P, DLe (Z.obj P) (X.obj P) := fun P => by rw [hX P]; exact DLe_hi _
  exact hZ.false { app := fun P => ⟨⟨hle P⟩⟩, naturality := fun _ _ _ => rfl }

end W47_268068

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268068.main) := by
  intro h
  obtain ⟨e⟩ := h W47_268068.JJ W47_268068.CC W47_268068.DD
  exact W47_268068.not_QQ_G (W47_268068.QQ_transfer e W47_268068.QQ_S)
