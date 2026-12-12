import OMAStatements.S_mo_404256
import Mathlib
-- Credit: @pankajarm

namespace OMA.P404256
open OMA.S_mo_404256

universe u w

variable {C : AddCat.{u}}

theorem comp_zero' {X Y Z : C.Obj} (f : C.Hom X Y) : C.comp f (0 : C.Hom Y Z) = 0 := by
  have h := C.comp_add f (0 : C.Hom Y Z) 0
  rw [add_zero] at h
  calc C.comp f 0 = (C.comp f 0 + C.comp f 0) - C.comp f 0 := by abel
    _ = C.comp f 0 - C.comp f 0 := by rw [← h]
    _ = 0 := sub_self _

theorem zero_comp' {X Y Z : C.Obj} (g : C.Hom Y Z) : C.comp (0 : C.Hom X Y) g = 0 := by
  have h := C.add_comp (0 : C.Hom X Y) 0 g
  rw [add_zero] at h
  calc C.comp 0 g = (C.comp 0 g + C.comp 0 g) - C.comp 0 g := by abel
    _ = C.comp 0 g - C.comp 0 g := by rw [← h]
    _ = 0 := sub_self _

def isoRefl (X : C.Obj) : CatIso C X X := ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩

def isoSymm {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

def isoTrans {X Y Z : C.Obj} (e : CatIso C X Y) (e' : CatIso C Y Z) : CatIso C X Z :=
  ⟨C.comp e.hom e'.hom, C.comp e'.inv e.inv,
    by rw [C.comp_assoc, ← C.comp_assoc e'.hom, e'.hom_inv, C.id_comp, e.hom_inv],
    by rw [C.comp_assoc, ← C.comp_assoc e.inv, e.inv_hom, C.id_comp, e'.inv_hom]⟩

theorem id_zero_of_iso {X Y : C.Obj} (e : CatIso C X Y) (h : C.id Y = 0) : C.id X = 0 := by
  rw [← e.hom_inv, ← C.comp_id e.hom, h, comp_zero', zero_comp']

def isoZero {X : C.Obj} (h : C.id X = 0) : CatIso C X C.zeroObj :=
  ⟨0, 0, by rw [zero_comp', h], by rw [zero_comp', C.zero_from _ (C.id _)]⟩

def isoOfIdZero {X Y : C.Obj} (hX : C.id X = 0) (hY : C.id Y = 0) : CatIso C X Y :=
  isoTrans (isoZero hX) (isoSymm (isoZero hY))

def mapIso (F : AddEndo C) {X Y : C.Obj} (e : CatIso C X Y) : CatIso C (F.obj X) (F.obj Y) :=
  ⟨F.map e.hom, F.map e.inv, by rw [← F.map_comp, e.hom_inv, F.map_id],
    by rw [← F.map_comp, e.inv_hom, F.map_id]⟩

/-! biproduct toolkit -/

def lift {X Y Z : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) : C.Hom Z (C.biprodObj X Y) :=
  C.comp f (C.inl X Y) + C.comp g (C.inr X Y)

def desc {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) : C.Hom (C.biprodObj X Y) Z :=
  C.comp (C.fst X Y) f + C.comp (C.snd X Y) g

theorem lift_fst {X Y Z : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) :
    C.comp (lift f g) (C.fst X Y) = f := by
  unfold lift
  rw [C.add_comp, C.comp_assoc, C.comp_assoc, C.fst_inl, C.fst_inr, C.comp_id, comp_zero',
    add_zero]

theorem lift_snd {X Y Z : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) :
    C.comp (lift f g) (C.snd X Y) = g := by
  unfold lift
  rw [C.add_comp, C.comp_assoc, C.comp_assoc, C.snd_inl, C.snd_inr, C.comp_id, comp_zero',
    zero_add]

theorem lift_fst_assoc {X Y Z W : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) (h : C.Hom X W) :
    C.comp (lift f g) (C.comp (C.fst X Y) h) = C.comp f h := by
  rw [← C.comp_assoc, lift_fst]

theorem lift_snd_assoc {X Y Z W : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) (h : C.Hom Y W) :
    C.comp (lift f g) (C.comp (C.snd X Y) h) = C.comp g h := by
  rw [← C.comp_assoc, lift_snd]

theorem inl_desc {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) :
    C.comp (C.inl X Y) (desc f g) = f := by
  unfold desc
  rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc, C.fst_inl, C.snd_inl, C.id_comp, zero_comp',
    add_zero]

theorem inr_desc {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) :
    C.comp (C.inr X Y) (desc f g) = g := by
  unfold desc
  rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc, C.fst_inr, C.snd_inr, C.id_comp, zero_comp',
    zero_add]

theorem fst_inl_assoc {X Y W : C.Obj} (h : C.Hom X W) :
    C.comp (C.inl X Y) (C.comp (C.fst X Y) h) = h := by
  rw [← C.comp_assoc, C.fst_inl, C.id_comp]

theorem fst_inr_assoc {X Y W : C.Obj} (h : C.Hom X W) :
    C.comp (C.inr X Y) (C.comp (C.fst X Y) h) = 0 := by
  rw [← C.comp_assoc, C.fst_inr, zero_comp']

theorem snd_inl_assoc {X Y W : C.Obj} (h : C.Hom Y W) :
    C.comp (C.inl X Y) (C.comp (C.snd X Y) h) = 0 := by
  rw [← C.comp_assoc, C.snd_inl, zero_comp']

theorem snd_inr_assoc {X Y W : C.Obj} (h : C.Hom Y W) :
    C.comp (C.inr X Y) (C.comp (C.snd X Y) h) = h := by
  rw [← C.comp_assoc, C.snd_inr, C.id_comp]

theorem eq_lift {X Y Z : C.Obj} (k : C.Hom Z (C.biprodObj X Y)) :
    k = lift (C.comp k (C.fst X Y)) (C.comp k (C.snd X Y)) := by
  unfold lift
  rw [C.comp_assoc, C.comp_assoc, ← C.comp_add, C.biprod_total, C.comp_id]

theorem eq_desc {X Y Z : C.Obj} (k : C.Hom (C.biprodObj X Y) Z) :
    k = desc (C.comp (C.inl X Y) k) (C.comp (C.inr X Y) k) := by
  unfold desc
  rw [← C.comp_assoc, ← C.comp_assoc, ← C.add_comp, C.biprod_total, C.id_comp]

theorem hom_ext {X Y Z : C.Obj} {k k' : C.Hom Z (C.biprodObj X Y)}
    (h1 : C.comp k (C.fst X Y) = C.comp k' (C.fst X Y))
    (h2 : C.comp k (C.snd X Y) = C.comp k' (C.snd X Y)) : k = k' := by
  rw [eq_lift k, eq_lift k', h1, h2]

theorem hom_ext' {X Y Z : C.Obj} {k k' : C.Hom (C.biprodObj X Y) Z}
    (h1 : C.comp (C.inl X Y) k = C.comp (C.inl X Y) k')
    (h2 : C.comp (C.inr X Y) k = C.comp (C.inr X Y) k') : k = k' := by
  rw [eq_desc k, eq_desc k', h1, h2]

def bimap {X Y X' Y' : C.Obj} (f : C.Hom X X') (g : C.Hom Y Y') :
    C.Hom (C.biprodObj X Y) (C.biprodObj X' Y') :=
  lift (C.comp (C.fst X Y) f) (C.comp (C.snd X Y) g)

theorem bimap_fst {X Y X' Y' : C.Obj} (f : C.Hom X X') (g : C.Hom Y Y') :
    C.comp (bimap f g) (C.fst X' Y') = C.comp (C.fst X Y) f := lift_fst _ _

theorem bimap_snd {X Y X' Y' : C.Obj} (f : C.Hom X X') (g : C.Hom Y Y') :
    C.comp (bimap f g) (C.snd X' Y') = C.comp (C.snd X Y) g := lift_snd _ _

theorem inl_bimap {X Y X' Y' : C.Obj} (f : C.Hom X X') (g : C.Hom Y Y') :
    C.comp (C.inl X Y) (bimap f g) = C.comp f (C.inl X' Y') := by
  apply hom_ext
  · rw [C.comp_assoc, bimap_fst, fst_inl_assoc, C.comp_assoc, C.fst_inl, C.comp_id]
  · rw [C.comp_assoc, bimap_snd, snd_inl_assoc, C.comp_assoc, C.snd_inl, comp_zero']

theorem inr_bimap {X Y X' Y' : C.Obj} (f : C.Hom X X') (g : C.Hom Y Y') :
    C.comp (C.inr X Y) (bimap f g) = C.comp g (C.inr X' Y') := by
  apply hom_ext
  · rw [C.comp_assoc, bimap_fst, fst_inr_assoc, C.comp_assoc, C.fst_inr, comp_zero']
  · rw [C.comp_assoc, bimap_snd, snd_inr_assoc, C.comp_assoc, C.snd_inr, C.comp_id]

theorem bimap_comp {X Y X' Y' X'' Y'' : C.Obj} (f : C.Hom X X') (g : C.Hom Y Y')
    (f' : C.Hom X' X'') (g' : C.Hom Y' Y'') :
    C.comp (bimap f g) (bimap f' g') = bimap (C.comp f f') (C.comp g g') := by
  apply hom_ext
  · rw [C.comp_assoc, bimap_fst, bimap_fst, ← C.comp_assoc, bimap_fst, C.comp_assoc]
  · rw [C.comp_assoc, bimap_snd, bimap_snd, ← C.comp_assoc, bimap_snd, C.comp_assoc]

theorem bimap_id (X Y : C.Obj) : bimap (C.id X) (C.id Y) = C.id (C.biprodObj X Y) := by
  apply hom_ext
  · rw [bimap_fst, C.comp_id, C.id_comp]
  · rw [bimap_snd, C.comp_id, C.id_comp]

theorem bimap_add {X Y X' Y' : C.Obj} (f f' : C.Hom X X') (g g' : C.Hom Y Y') :
    bimap (f + f') (g + g') = bimap f g + bimap f' g' := by
  apply hom_ext
  · rw [bimap_fst, C.add_comp, bimap_fst, bimap_fst, C.comp_add]
  · rw [bimap_snd, C.add_comp, bimap_snd, bimap_snd, C.comp_add]

theorem bimap_zero (X Y X' Y' : C.Obj) :
    bimap (0 : C.Hom X X') (0 : C.Hom Y Y') = 0 := by
  apply hom_ext
  · rw [bimap_fst, comp_zero', zero_comp']
  · rw [bimap_snd, comp_zero', zero_comp']

def bimapIso {X Y X' Y' : C.Obj} (e : CatIso C X X') (e' : CatIso C Y Y') :
    CatIso C (C.biprodObj X Y) (C.biprodObj X' Y') :=
  ⟨bimap e.hom e'.hom, bimap e.inv e'.inv,
    by rw [bimap_comp, e.hom_inv, e'.hom_inv, bimap_id],
    by rw [bimap_comp, e.inv_hom, e'.inv_hom, bimap_id]⟩

theorem braid_sq (X Y : C.Obj) :
    C.comp (lift (C.snd X Y) (C.fst X Y)) (lift (C.snd Y X) (C.fst Y X)) =
      C.id (C.biprodObj X Y) := by
  apply hom_ext
  · rw [C.comp_assoc, lift_fst, lift_snd, C.id_comp]
  · rw [C.comp_assoc, lift_snd, lift_fst, C.id_comp]

def braidIso (X Y : C.Obj) : CatIso C (C.biprodObj X Y) (C.biprodObj Y X) :=
  ⟨lift (C.snd X Y) (C.fst X Y), lift (C.snd Y X) (C.fst Y X), braid_sq X Y, braid_sq Y X⟩

def assocIso (X Y Z : C.Obj) :
    CatIso C (C.biprodObj (C.biprodObj X Y) Z) (C.biprodObj X (C.biprodObj Y Z)) :=
  ⟨lift (C.comp (C.fst _ _) (C.fst _ _)) (lift (C.comp (C.fst _ _) (C.snd _ _)) (C.snd _ _)),
   lift (lift (C.fst _ _) (C.comp (C.snd _ _) (C.fst _ _))) (C.comp (C.snd _ _) (C.snd _ _)),
   by
    apply hom_ext
    · rw [C.comp_assoc, lift_fst, C.id_comp]
      apply hom_ext
      · rw [C.comp_assoc, lift_fst, lift_fst]
      · rw [C.comp_assoc, lift_snd, ← C.comp_assoc, lift_snd, lift_fst]
    · rw [C.comp_assoc, lift_snd, C.id_comp, ← C.comp_assoc, lift_snd, lift_snd],
   by
    apply hom_ext
    · rw [C.comp_assoc, lift_fst, C.id_comp, ← C.comp_assoc, lift_fst, lift_fst]
    · rw [C.comp_assoc, lift_snd, C.id_comp]
      apply hom_ext
      · rw [C.comp_assoc, lift_fst, ← C.comp_assoc, lift_fst, lift_snd]
      · rw [C.comp_assoc, lift_snd, lift_snd]⟩

theorem interchange_sq (A B D E : C.Obj) :
    C.comp
      (lift (lift (C.comp (C.fst _ _) (C.fst A B)) (C.comp (C.snd _ _) (C.fst D E)))
        (lift (C.comp (C.fst _ _) (C.snd A B)) (C.comp (C.snd _ _) (C.snd D E))))
      (lift (lift (C.comp (C.fst _ _) (C.fst A D)) (C.comp (C.snd _ _) (C.fst B E)))
        (lift (C.comp (C.fst _ _) (C.snd A D)) (C.comp (C.snd _ _) (C.snd B E)))) =
      C.id _ := by
  apply hom_ext
  · rw [C.comp_assoc, lift_fst, C.id_comp]
    apply hom_ext
    · rw [C.comp_assoc, lift_fst, ← C.comp_assoc, lift_fst, lift_fst]
    · rw [C.comp_assoc, lift_snd, ← C.comp_assoc, lift_snd, lift_fst]
  · rw [C.comp_assoc, lift_snd, C.id_comp]
    apply hom_ext
    · rw [C.comp_assoc, lift_fst, ← C.comp_assoc, lift_fst, lift_snd]
    · rw [C.comp_assoc, lift_snd, ← C.comp_assoc, lift_snd, lift_snd]

def interchangeIso (A B D E : C.Obj) :
    CatIso C (C.biprodObj (C.biprodObj A B) (C.biprodObj D E))
      (C.biprodObj (C.biprodObj A D) (C.biprodObj B E)) :=
  ⟨_, _, interchange_sq A B D E, interchange_sq A D B E⟩

def unitRIso (X : C.Obj) : CatIso C (C.biprodObj X C.zeroObj) X :=
  ⟨C.fst _ _, C.inl _ _,
    by
      apply hom_ext
      · rw [C.comp_assoc, C.fst_inl, C.comp_id, C.id_comp]
      · rw [C.id_comp]; exact (C.zero_to _ _).trans (C.zero_to _ _).symm,
    C.fst_inl _ _⟩

theorem id_biprod_zero {X Y : C.Obj} (hX : C.id X = 0) (hY : C.id Y = 0) :
    C.id (C.biprodObj X Y) = 0 := by
  rw [← C.biprod_total, ← C.comp_id (C.fst X Y), ← C.comp_id (C.snd X Y), hX, hY,
    comp_zero', comp_zero', zero_comp', zero_comp', add_zero]

theorem id_left_zero {X Y : C.Obj} (h : C.id (C.biprodObj X Y) = 0) : C.id X = 0 := by
  rw [← C.fst_inl X Y, ← C.comp_id (C.inl X Y), h, comp_zero', zero_comp']

theorem id_right_zero {X Y : C.Obj} (h : C.id (C.biprodObj X Y) = 0) : C.id Y = 0 := by
  rw [← C.snd_inr X Y, ← C.comp_id (C.inr X Y), h, comp_zero', zero_comp']

/-! collapse -/

theorem collapse {S : Type w} [Semiring S] (A : SemiringCatAction S C) (s : S)
    (hs : (1 : S) + s = 0) (X : C.Obj) : C.id X = 0 := by
  obtain ⟨e1⟩ := A.add_act 1 s X
  rw [hs] at e1
  obtain ⟨e0⟩ := A.zero_act X
  obtain ⟨eo⟩ := A.one_act X
  have hB := id_zero_of_iso (isoTrans (isoSymm e1) e0) (C.zero_from _ _)
  exact id_zero_of_iso (isoSymm eo) (id_left_zero hB)

/-! Nat action -/

def natObj (C : AddCat.{u}) : ℕ → C.Obj → C.Obj
  | 0, _ => C.zeroObj
  | n + 1, X => C.biprodObj X (natObj C n X)

def natMap (C : AddCat.{u}) {X Y : C.Obj} : (n : ℕ) → C.Hom X Y → C.Hom (natObj C n X) (natObj C n Y)
  | 0, _ => 0
  | n + 1, f => bimap f (natMap C n f)

def natEndo (C : AddCat.{u}) (n : ℕ) : AddEndo C where
  obj := natObj C n
  map := natMap C n
  map_id X := by
    induction n with
    | zero => exact (C.zero_from _ _).symm
    | succ n ih => show bimap _ _ = _; rw [ih, bimap_id]; rfl
  map_comp f g := by
    induction n with
    | zero => exact (zero_comp' _).symm
    | succ n ih => show bimap _ _ = C.comp (bimap _ _) (bimap _ _); rw [ih, bimap_comp]
  map_add f g := by
    induction n with
    | zero => exact (add_zero 0).symm
    | succ n ih => show bimap _ _ = bimap _ _ + bimap _ _; rw [ih, bimap_add]; rfl

def sesZero : ShortExactSeq C C.zeroObj C.zeroObj C.zeroObj where
  i := 0
  p := 0
  exact := zero_comp' _
  mono_i f _ := ⟨0, by rw [zero_comp']; exact (C.zero_to _ _).symm,
    fun g' _ => (C.zero_to _ g').trans (C.zero_to _ 0).symm⟩
  epi_p f _ := ⟨0, by rw [zero_comp']; exact (C.zero_from _ _).symm,
    fun g' _ => (C.zero_from _ g').trans (C.zero_from _ 0).symm⟩

def sesBiprod {Y1 E1 X1 Y2 E2 X2 : C.Obj} (s1 : ShortExactSeq C Y1 E1 X1)
    (s2 : ShortExactSeq C Y2 E2 X2) :
    ShortExactSeq C (C.biprodObj Y1 Y2) (C.biprodObj E1 E2) (C.biprodObj X1 X2) where
  i := bimap s1.i s2.i
  p := bimap s1.p s2.p
  exact := by rw [bimap_comp, s1.exact, s2.exact, bimap_zero]
  mono_i := by
    intro Z f hf
    have h1 : C.comp (C.comp f (C.fst _ _)) s1.p = 0 := by
      rw [C.comp_assoc, ← bimap_fst s1.p s2.p, ← C.comp_assoc, hf, zero_comp']
    have h2 : C.comp (C.comp f (C.snd _ _)) s2.p = 0 := by
      rw [C.comp_assoc, ← bimap_snd s1.p s2.p, ← C.comp_assoc, hf, zero_comp']
    obtain ⟨g1, hg1, u1⟩ := s1.mono_i _ h1
    obtain ⟨g2, hg2, u2⟩ := s2.mono_i _ h2
    refine ⟨lift g1 g2, ?_, ?_⟩
    · apply hom_ext
      · rw [C.comp_assoc, bimap_fst, ← C.comp_assoc, lift_fst, hg1]
      · rw [C.comp_assoc, bimap_snd, ← C.comp_assoc, lift_snd, hg2]
    · intro g' hg'
      have e1 : C.comp g' (C.fst _ _) = g1 := u1 _ (by
        rw [C.comp_assoc, ← bimap_fst s1.i s2.i, ← C.comp_assoc, hg'])
      have e2 : C.comp g' (C.snd _ _) = g2 := u2 _ (by
        rw [C.comp_assoc, ← bimap_snd s1.i s2.i, ← C.comp_assoc, hg'])
      apply hom_ext
      · rw [e1, lift_fst]
      · rw [e2, lift_snd]
  epi_p := by
    intro Z f hf
    have h1 : C.comp s1.i (C.comp (C.inl _ _) f) = 0 := by
      rw [← C.comp_assoc, ← inl_bimap s1.i s2.i, C.comp_assoc, hf, comp_zero']
    have h2 : C.comp s2.i (C.comp (C.inr _ _) f) = 0 := by
      rw [← C.comp_assoc, ← inr_bimap s1.i s2.i, C.comp_assoc, hf, comp_zero']
    obtain ⟨g1, hg1, u1⟩ := s1.epi_p _ h1
    obtain ⟨g2, hg2, u2⟩ := s2.epi_p _ h2
    refine ⟨desc g1 g2, ?_, ?_⟩
    · apply hom_ext'
      · rw [← C.comp_assoc, inl_bimap, C.comp_assoc, inl_desc, hg1]
      · rw [← C.comp_assoc, inr_bimap, C.comp_assoc, inr_desc, hg2]
    · intro g' hg'
      have e1 : C.comp (C.inl _ _) g' = g1 := u1 _ (by
        rw [← C.comp_assoc, ← inl_bimap s1.p s2.p, C.comp_assoc, hg'])
      have e2 : C.comp (C.inr _ _) g' = g2 := u2 _ (by
        rw [← C.comp_assoc, ← inr_bimap s1.p s2.p, C.comp_assoc, hg'])
      apply hom_ext'
      · rw [e1, inl_desc]
      · rw [e2, inr_desc]

theorem natEndo_exact (C : AddCat.{u}) (n : ℕ) : (natEndo C n).IsExact := by
  induction n with
  | zero =>
    intro Y E X s
    exact ⟨sesZero, rfl, rfl⟩
  | succ n ih =>
    intro Y E X s
    obtain ⟨s', hi, hp⟩ := ih s
    refine ⟨sesBiprod s s', ?_, ?_⟩
    · show bimap s.i s'.i = bimap s.i (natMap C n s.i)
      rw [hi]; rfl
    · show bimap s.p s'.p = bimap s.p (natMap C n s.p)
      rw [hp]; rfl

theorem natObj_zero_id (C : AddCat.{u}) (m : ℕ) : C.id (natObj C m C.zeroObj) = 0 := by
  induction m with
  | zero => exact C.zero_from _ _
  | succ m ih => exact id_biprod_zero (C.zero_from _ _) ih

def natAddIso (C : AddCat.{u}) (m X) : (n : ℕ) →
    CatIso C (natObj C (m + n) X) (C.biprodObj (natObj C m X) (natObj C n X))
  | 0 => isoSymm (unitRIso _)
  | n + 1 =>
    isoTrans (bimapIso (isoRefl X) (natAddIso C m X n))
      (isoTrans (isoSymm (assocIso _ _ _))
        (isoTrans (bimapIso (braidIso _ _) (isoRefl _)) (assocIso _ _ _)))

def natBiprodIso (C : AddCat.{u}) (X Y : C.Obj) : (n : ℕ) →
    CatIso C (natObj C n (C.biprodObj X Y)) (C.biprodObj (natObj C n X) (natObj C n Y))
  | 0 => isoSymm (unitRIso _)
  | n + 1 =>
    isoTrans (bimapIso (isoRefl _) (natBiprodIso C X Y n)) (interchangeIso _ _ _ _)

def natMulIso (C : AddCat.{u}) (m : ℕ) (X : C.Obj) : (n : ℕ) →
    CatIso C (natObj C (m * n) X) (natObj C m (natObj C n X))
  | 0 => isoOfIdZero (C.zero_from _ _) (natObj_zero_id C m)
  | n + 1 =>
    isoTrans (natAddIso C (m * n) X m)
      (isoTrans (bimapIso (natMulIso C m X n) (isoRefl _))
        (isoTrans (braidIso _ _) (isoSymm (natBiprodIso C X (natObj C n X) m))))

def natAction (C : AddCat.{u}) : SemiringCatAction ℕ C where
  act := natEndo C
  act_exact := natEndo_exact C
  act_biprod r X Y := ⟨natBiprodIso C X Y r⟩
  add_act r s X := ⟨natAddIso C r X s⟩
  mul_act r s X := ⟨natMulIso C r X s⟩
  one_act X := ⟨unitRIso X⟩
  zero_act _ := ⟨isoRefl _⟩

/-! decategorification -/

theorem isoRel_equiv (C : AddCat.{u}) : Equivalence (IsoRel C) :=
  ⟨fun X => ⟨isoRefl X⟩, fun ⟨e⟩ => ⟨isoSymm e⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨isoTrans e e'⟩⟩

theorem isoRel_of_eq {C : AddCat.{u}} {X Y : C.Obj}
    (h : Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y) : IsoRel C X Y :=
  (isoRel_equiv C).eqvGen_iff.mp (Quot.eqvGen_exact h)

def isoAdd (C : AddCat.{u}) : IsoClass C → IsoClass C → IsoClass C :=
  Quot.map₂ C.biprodObj (fun a _ _ h => h.elim fun e => ⟨bimapIso (isoRefl a) e⟩)
    (fun _ _ b h => h.elim fun e => ⟨bimapIso e (isoRefl b)⟩)

def isoSmul {S : Type w} [Semiring S] (hact : SemiringCatAction S C) (r : S) :
    IsoClass C → IsoClass C :=
  Quot.map (hact.act r).obj (fun _ _ h => h.elim fun e => ⟨mapIso _ e⟩)

def semimod {S : Type w} [Semiring S] (C : AddCat.{u}) (hact : SemiringCatAction S C) :
    SemimoduleData S (IsoClass C) where
  zero := Quot.mk _ C.zeroObj
  add := isoAdd C
  smul := isoSmul hact
  add_assoc x y z := by
    induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind
    exact Quot.sound ⟨assocIso _ _ _⟩
  zero_add x := by
    induction x using Quot.ind
    exact Quot.sound ⟨isoTrans (braidIso _ _) (unitRIso _)⟩
  add_zero x := by
    induction x using Quot.ind
    exact Quot.sound ⟨unitRIso _⟩
  add_comm x y := by
    induction x using Quot.ind; induction y using Quot.ind
    exact Quot.sound ⟨braidIso _ _⟩
  smul_add r x y := by
    induction x using Quot.ind; induction y using Quot.ind
    exact Quot.sound (hact.act_biprod _ _ _)
  add_smul r s x := by
    induction x using Quot.ind
    exact Quot.sound (hact.add_act _ _ _)
  mul_smul r s x := by
    induction x using Quot.ind
    exact Quot.sound (hact.mul_act _ _ _)
  one_smul x := by
    induction x using Quot.ind
    exact Quot.sound (hact.one_act _)
  zero_smul x := by
    induction x using Quot.ind
    exact Quot.sound (hact.zero_act _)
  zero_sum_free x y h := by
    induction x using Quot.ind with | _ X => ?_
    induction y using Quot.ind with | _ Y => ?_
    obtain ⟨e⟩ := isoRel_of_eq h
    have hB := id_zero_of_iso e (C.zero_from _ _)
    exact ⟨Quot.sound ⟨isoZero (id_left_zero hB)⟩, Quot.sound ⟨isoZero (id_right_zero hB)⟩⟩

theorem finFree_nontrivial (R' : Type u) [Ring R'] [Nontrivial R'] :
    IsNontrivialCat (finFreeCat R') := by
  refine ⟨⟨1⟩, fun h => ?_⟩
  have h2 := congrFun (congrFun h 0) 0
  exact one_ne_zero (α := R') h2

theorem solve_all :
    (∀ (R : Type w) [Ring R] (C : AddCat.{u}),
      SemiringCatAction R C →
      ∀ X : C.Obj, C.id X = 0 ∧ Nonempty (CatIso C X C.zeroObj)) ∧
    (∀ (R : Type w) [Ring R] (R' : Type u) [Ring R'] [Nontrivial R'],
      SemiringCatAction R (finFreeCat R') → False) ∧
    (∀ (S : Type w) [Semiring S] (C : AddCat.{u}),
      IsNontrivialCat C → SemiringCatAction S C → ∀ s : S, (1 : S) + s ≠ 0) ∧
    (∀ (C : AddCat.{u}), Nonempty (SemiringCatAction Nat C)) ∧
    (∀ (R' : Type u) [Ring R'] [Nontrivial R'],
      IsNontrivialCat (finFreeCat R') ∧ Nonempty (SemiringCatAction Nat (finFreeCat R'))) ∧
    (∀ (S : Type w) [Semiring S] (C : AddCat.{u}) (hact : SemiringCatAction S C),
      ∃ M : SemimoduleData S (IsoClass C),
        M.zero = Quot.mk (IsoRel C) C.zeroObj ∧
        (∀ X Y : C.Obj,
          M.add (Quot.mk (IsoRel C) X) (Quot.mk (IsoRel C) Y) =
            Quot.mk (IsoRel C) (C.biprodObj X Y)) ∧
        (∀ (r : S) (X : C.Obj),
          M.smul r (Quot.mk (IsoRel C) X) = Quot.mk (IsoRel C) ((hact.act r).obj X))) := by
  refine ⟨?_, ?_, ?_, fun C => ⟨natAction C⟩, fun R' _ _ => ⟨finFree_nontrivial R', ⟨natAction _⟩⟩,
    fun S _ C hact => ⟨semimod C hact, rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · intro R _ C A X
    have h := collapse A (-1) (add_neg_cancel 1) X
    exact ⟨h, ⟨isoZero h⟩⟩
  · intro R _ R' _ _ A
    obtain ⟨X, hX⟩ := finFree_nontrivial R'
    exact hX (collapse A (-1) (add_neg_cancel 1) X)
  · intro S _ C ⟨Y, hX⟩ A s hs
    exact hX (collapse A s hs Y)

end OMA.P404256

theorem OMA.solution : type_of% @OMA.S_mo_404256.main := OMA.P404256.solve_all
