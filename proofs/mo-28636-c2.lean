import OMAStatements.S_mo_28636_c2
import Mathlib

namespace P28636
open CategoryTheory Opposite

section
variable {C : Type 1} [Category.{0} C] {P : Type} [PartialOrder P] (H : P → Prop)
  (down : ∀ x y, x ≤ y → H y → H x) (F : {x // H x}ᵒᵖ ⥤ C) (L : C)
  (p : ∀ x : {x // H x}, L ⟶ F.obj (op x))
  (hp : ∀ (x y : {x // H x}) (h : x ≤ y), p y ≫ F.map (homOfLE h).op = p x)

open Classical in
noncomputable def ob (x : P) : C := if h : H x then F.obj (op ⟨x, h⟩) else L

lemma ob1 {x : P} (h : H x) : ob H F L x = F.obj (op ⟨x, h⟩) := dif_pos h
lemma ob2 {x : P} (h : ¬ H x) : ob H F L x = L := dif_neg h

open Classical in
noncomputable def q (x : P) : L ⟶ ob H F L x :=
  if h : H x then p ⟨x, h⟩ ≫ eqToHom (ob1 H F L h).symm else eqToHom (ob2 H F L h).symm

open Classical in
noncomputable def mp {x y : P} (hxy : x ≤ y) : ob H F L y ⟶ ob H F L x :=
  if h : H y then eqToHom (ob1 H F L h) ≫
      F.map (homOfLE (show (⟨x, down x y hxy h⟩ : {x // H x}) ≤ ⟨y, h⟩ from hxy)).op ≫
      eqToHom (ob1 H F L (down x y hxy h)).symm
  else eqToHom (ob2 H F L h) ≫ q H F L p x

include hp in
lemma q_mp {x y : P} (hxy : x ≤ y) : q H F L p y ≫ mp H down F L p hxy = q H F L p x := by
  by_cases h : H y
  · have hx := down x y hxy h
    have := hp ⟨x, hx⟩ ⟨y, h⟩ hxy
    simp [q, mp, h, hx, reassoc_of% this]
  · simp [q, mp, h]

noncomputable def ext : Pᵒᵖ ⥤ C where
  obj x := ob H F L x.unop
  map f := mp H down F L p (leOfHom f.unop)
  map_id x := by
    by_cases h : H x.unop
    · have : (homOfLE (le_refl (⟨x.unop, h⟩ : {x // H x}))).op = 𝟙 _ := rfl
      simp [mp, h, this]
    · simp [mp, q, h]
  map_comp {x y z} f g := by
    by_cases h : H x.unop
    · have hy := down _ _ (leOfHom f.unop) h
      have hz := down _ _ (leOfHom g.unop) hy
      simp only [mp, h, hy, dif_pos, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← F.map_comp_assoc]
      rfl
    · have := q_mp H down F L p hp (leOfHom g.unop)
      have e : ∀ {w : P} (hw : w ≤ x.unop), mp H down F L p hw = eqToHom (ob2 H F L h) ≫ q H F L p w :=
        fun hw => dif_neg h
      rw [e, e, Category.assoc]
      exact congrArg (fun t => eqToHom (ob2 H F L h) ≫ t) this.symm

include down hp in
lemma exists_ext : ∃ G : Pᵒᵖ ⥤ C,
    (Monotone.functor (f := fun S : {x // H x} => S.1) (fun _ _ h => h)).op ⋙ G = F := by
  refine ⟨ext H down F L p hp, CategoryTheory.Functor.ext (fun x => ob1 H F L x.unop.2) ?_⟩
  intro x y f
  have h := x.unop.2
  exact dif_pos h
end

/-- A finite poset diagram with a bottom element has a cone when pullbacks exist. -/
lemma cone {C : Type 1} [Category.{0} C] [Limits.HasPullbacks C] {Q : Type} [PartialOrder Q] [Finite Q]
    (b : Q) (hb : ∀ x, b ≤ x) (F : Qᵒᵖ ⥤ C) :
    ∃ (L : C) (p : ∀ x : Q, L ⟶ F.obj (op x)),
      ∀ (x y : Q) (h : x ≤ y), p y ≫ F.map (homOfLE h).op = p x := by
  haveI := Fintype.ofFinite Q
  haveI : Limits.HasPullbacks (Over (F.obj (op b))) := inferInstance
  haveI : Limits.HasFiniteLimits (Over (F.obj (op b))) := Limits.hasFiniteLimits_of_hasTerminal_and_pullbacks
  let K : Qᵒᵖ ⥤ Over (F.obj (op b)) :=
    { obj := fun x => Over.mk (F.map (homOfLE (hb x.unop)).op)
      map := fun f => Over.homMk (F.map f) (by
        simp only [Over.mk_left, Over.mk_hom]; rw [← F.map_comp]; rfl) }
  refine ⟨(Limits.limit K).left, fun x => (Limits.limit.π K (op x)).left, fun x y h => ?_⟩
  have := congrArg CommaMorphism.left (Limits.limit.w K (homOfLE h).op)
  exact this

end P28636

open CategoryTheory Opposite P28636 in
theorem OMA.solution : type_of% @OMA.S_mo_28636_c2.main := by
  intro C _ _ n k hn F
  let H : OMA.S_mo_28636_c2.Face n → Prop := fun S => S.1 ≠ Finset.univ ∧ S.1 ≠ Finset.univ.erase k
  have down : ∀ x y, x ≤ y → H y → H x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy ⟨h1, h2⟩
    have hxy : x ⊆ y := hxy
    have key : ∀ z : Finset (Fin (n+1)), Finset.univ.erase k ⊆ z → z = Finset.univ ∨ z = Finset.univ.erase k := by
      intro z hz
      by_cases hk : k ∈ z
      · left; ext i; by_cases hi : i = k
        · simp [hi, hk]
        · simp [hz (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)]
      · right; ext i; constructor
        · intro hi; simp; rintro rfl; exact hk hi
        · exact fun hi => hz hi
    constructor
    · rintro (rfl : x = _); exact h1 (Finset.univ_subset_iff.1 hxy)
    · rintro (rfl : x = _); exact (key y hxy).elim h1 h2
  have hins : ∀ x : {x // H x}, H ⟨insert k x.1.1, Finset.insert_nonempty _ _⟩ := by
    rintro ⟨⟨x, hx⟩, h1, h2⟩
    constructor
    · intro h
      have h : insert k x = Finset.univ := h
      by_cases hk : k ∈ x
      · exact h1 (by rw [← h]; exact (Finset.insert_eq_self.2 hk).symm)
      · exact h2 (by rw [← h]; exact (Finset.erase_insert hk).symm)
    · intro h
      have h : insert k x = Finset.univ.erase k := h
      have : k ∈ Finset.univ.erase k := h ▸ Finset.mem_insert_self k x
      simp at this
  have hk : H ⟨{k}, Finset.singleton_nonempty k⟩ := by
    constructor
    · intro h
      have := congrArg Finset.card h
      simp at this; omega
    · intro h
      have h : ({k} : Finset (Fin (n+1))) = Finset.univ.erase k := h
      have : k ∈ Finset.univ.erase k := h ▸ Finset.mem_singleton_self k
      simp at this
  let Q := {x : {x // H x} // k ∈ x.1.1}
  let i : Q ⥤ {x // H x} := Monotone.functor (f := fun x : Q => x.1) (fun _ _ h => h)
  obtain ⟨L, p, hp⟩ := cone (Q := Q) ⟨⟨_, hk⟩, Finset.mem_singleton_self k⟩
    (fun x => Finset.singleton_subset_iff.2 x.2) (i.op ⋙ F)
  let j : {x // H x} → Q := fun x => ⟨⟨_, hins x⟩, Finset.mem_insert_self _ _⟩
  have hj : ∀ x, x ≤ (j x).1 := fun x => Finset.subset_insert _ _
  refine exists_ext H down F L (fun x => p (j x) ≫ F.map (homOfLE (hj x)).op) ?_
  intro x y h
  have hxy : j x ≤ j y := Finset.insert_subset_insert k h
  rw [← hp _ _ hxy, Category.assoc, Category.assoc]
  exact congrArg (fun t => p (j y) ≫ t) ((F.map_comp (homOfLE (hj y)).op (homOfLE h).op).symm.trans
    (F.map_comp (i.map (homOfLE hxy)).op (homOfLE (hj x)).op))
