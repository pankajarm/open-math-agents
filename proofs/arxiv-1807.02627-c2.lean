import OMAStatements.S_arxiv_1807_02627_c2
import Mathlib.Logic.ExistsUnique

open OMA.S_arxiv_1807_02627_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627_c2.main := by
  intro X A
  constructor
  · constructor
    · rintro ⟨loops,post,pre⟩
      have localId (x : X) : ∃ u : A.hom x x,
          (∀ y (f : A.hom x y), A.comp u f = f) ∧
          (∀ y (g : A.hom y x), A.comp g u = g) := by
        obtain ⟨k⟩ := loops x
        obtain ⟨l,hl⟩ := pre k k
        obtain ⟨r,hr⟩ := post k k
        have left (y) (f : A.hom x y) : A.comp l f = f := by
          obtain ⟨h,rfl⟩ := post k f
          rw [← A.assoc,hl]
        have right (y) (f : A.hom y x) : A.comp f r = f := by
          obtain ⟨h,rfl⟩ := pre k f
          rw [A.assoc,hr]
        have eq := (left x r).symm.trans (right x l)
        exact ⟨l,left,eq ▸ right⟩
      let e (x : X) := Classical.choose (localId x)
      have u : units A e := fun {x y} f =>
        ⟨(Classical.choose_spec (localId x)).1 y f,(Classical.choose_spec (localId y)).2 x f⟩
      refine ⟨e,⟨u,?_⟩,?_⟩
      · intro x y f
        obtain ⟨g,hg⟩ := post f (e x)
        have same (h : A.hom y x) (hh : A.comp h f = e y) : h = g := by
          calc
            h = A.comp h (e x) := (u h).2.symm
            _ = A.comp (A.comp h f) g := by rw [A.assoc,hg]
            _ = g := by rw [hh,(u g).1]
        obtain ⟨h,hh⟩ := pre f (e y)
        rw [same h hh] at hh
        exact ⟨g,⟨hg,hh⟩,fun a ha => same a ha.2⟩
      · intro d hd
        funext x
        exact ((u (d x)).1).symm.trans (hd.1 (e x)).2
    · rintro ⟨e,⟨u,inv⟩,_⟩
      refine ⟨fun x => ⟨e x⟩,?_,?_⟩
      · intro x y z f g
        obtain ⟨i,⟨fi,_⟩,_⟩ := inv f
        exact ⟨A.comp i g,by rw [← A.assoc,fi,(u g).1]⟩
      · intro x y z f g
        obtain ⟨i,⟨_,if'⟩,_⟩ := inv f
        exact ⟨A.comp g i,by rw [A.assoc,if',(u g).2]⟩
  · intro Y B e d u G F M mult x
    obtain ⟨i,⟨fi,_⟩,_⟩ := G.2 (M (e x))
    have idem : B.comp (M (e x)) (M (e x)) = M (e x) := by
      rw [← mult,(u (e x)).1]
    calc
      _ = B.comp (M (e x)) (d (F x)) := (G.1 _).2.symm
      _ = _ := by rw [← fi, ← B.assoc,idem]
