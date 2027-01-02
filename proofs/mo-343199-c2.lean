import OMAStatements.S_mo_343199_c2
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

open CategoryTheory CategoryTheory.Limits OMA.S_mo_343199_c2
namespace TangentSquares

variable {C D S : Type} [SmallCategory C] [SmallCategory D] [SmallCategory S]
  {B L : S} {f : L ⟶ B} {T : C ⥤ Over B}
  {x y z : CategoricalPullback T (Over.map f)}

private lemma agree {p q : x ⟶ y} (h : p.fst = q.fst) : p = q := by
  refine CategoricalPullback.hom_ext h ?_
  have eq : (Over.map f).map p.snd = (Over.map f).map q.snd := by
    apply (cancel_epi x.iso.hom).mp
    rw [← p.w, ← q.w,h]
  exact Over.OverMorphism.ext (congrArg (fun k => k.left) eq)

private lemma restrict (p : x ⟶ y) (r : z ⟶ y) (s : x.fst ≅ z.fst)
    (h : s.hom ≫ r.fst = p.fst) : ∃ t : x ⟶ z, t.fst = s.hom := by
  let a := x.iso.inv ≫ T.map s.hom ≫ z.iso.hom
  have ha : a ≫ (Over.map f).map r.snd = (Over.map f).map p.snd := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc, ← r.w, ← Category.assoc (T.map s.hom), ← T.map_comp,
      h, p.w, Iso.inv_hom_id_assoc]
  have hl : a.left ≫ r.snd.left = p.snd.left :=
    congrArg (fun k => k.left) ha
  have w : a.left ≫ z.snd.hom = x.snd.hom := by
    rw [← Over.w r.snd, ← Category.assoc, hl, Over.w p.snd]
  let b : x.snd ⟶ z.snd := Over.homMk a.left w
  have hb : (Over.map f).map b = a := by apply Over.OverMorphism.ext; rfl
  refine ⟨⟨s.hom,b,?_⟩,rfl⟩
  rw [hb]
  dsimp only [a]
  rw [Iso.hom_inv_id_assoc]

private lemma lift (Q : D ⥤ CategoricalPullback T (Over.map f)) (hr : Restrictions Q)
    (hu : ∀ (m n : D) (p : Q.obj m ⟶ Q.obj n), IsIso p.fst → ∃! u, Q.map u = p)
    (m n : D) (p : Q.obj m ⟶ Q.obj n) : ∃! u, Q.map u = p := by
  obtain ⟨k,r,s,h,hfac⟩ := hr m n p.fst
  obtain ⟨t,ht⟩ := restrict p (Q.map r) s h
  obtain ⟨v,hv,huniq⟩ := hu m k t (by rw [ht]; infer_instance)
  refine ⟨v ≫ r,?_,?_⟩
  · change Q.map (v ≫ r) = p
    rw [Q.map_comp,hv]
    apply agree
    rw [CategoricalPullback.comp_fst,ht,h]
  · intro w hw
    obtain ⟨u,hu₁,hu₂⟩ := hfac w (by rw [hw])
    have e : u = v := huniq u (agree (hu₁.trans ht.symm))
    rw [← hu₂,e]

end TangentSquares
open TangentSquares

theorem OMA.solution : type_of% @OMA.S_mo_343199_c2.main := by
  intro I X _ D S _ _ B L f T Q hr
  constructor
  · intro he
    refine ⟨he.essSurj,?_⟩
    intro x y p _
    obtain ⟨u,hu⟩ := he.full.map_surjective p
    exact ⟨u,hu,fun v hv => he.faithful.map_injective (hv.trans hu.symm)⟩
  · rintro ⟨hs,hu⟩
    refine ⟨⟨?_⟩,⟨?_⟩,hs⟩
    · intro x y u v h
      exact (lift Q hr hu x y (Q.map v)).unique h rfl
    · intro x y p
      exact (lift Q hr hu x y p).exists
