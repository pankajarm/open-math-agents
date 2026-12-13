import OMAStatements.S_mo_49919
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.P49919

theorem cond_eq {C : Type} [SmallCategory C] {Z X Y : C}
    (u v : Z ⟶ X) (f : X ⟶ Y) (hf : u ≫ f = v ≫ f) :
    coyoneda.map f.op ≫ coyoneda.map u.op = coyoneda.map f.op ≫ coyoneda.map v.op := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hf]

theorem fork_cond {C : Type} [SmallCategory C] {Z X : C}
    (u v : Z ⟶ X) (s : Fork (coyoneda.map u.op) (coyoneda.map v.op)) (W : C) (x : s.pt.obj W) :
    u ≫ s.ι.app W x = v ≫ s.ι.app W x := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition W) x
  simpa using h

noncomputable def liftT {C : Type} [SmallCategory C] {Z X Y : C}
    (u v : Z ⟶ X) (f : X ⟶ Y) (hf : u ≫ f = v ≫ f) (hc : IsColimit (Cofork.ofπ f hf))
    (s : Fork (coyoneda.map u.op) (coyoneda.map v.op)) : s.pt ⟶ coyoneda.obj (op Y) where
  app W := TypeCat.ofHom fun x => (Cofork.IsColimit.desc' hc (s.ι.app W x) (fork_cond u v s W x)).1
  naturality W W' g := by
    ext x
    apply Cofork.IsColimit.hom_ext hc
    have h1 := (Cofork.IsColimit.desc' hc (s.ι.app W x) (fork_cond u v s W x)).2
    have h2 := (Cofork.IsColimit.desc' hc (s.ι.app W' (s.pt.map g x)) (fork_cond u v s W' _)).2
    have h3 := ConcreteCategory.congr_hom (s.ι.naturality g) x
    show f ≫ (Cofork.IsColimit.desc' hc (s.ι.app W' (s.pt.map g x)) (fork_cond u v s W' _)).1
      = f ≫ ((Cofork.IsColimit.desc' hc (s.ι.app W x) (fork_cond u v s W x)).1 ≫ g)
    rw [← Category.assoc]
    refine (h2.trans ?_).trans (congrArg (· ≫ g) h1).symm
    exact h3

theorem lift_fac {C : Type} [SmallCategory C] {Z X Y : C}
    (u v : Z ⟶ X) (f : X ⟶ Y) (hf : u ≫ f = v ≫ f) (hc : IsColimit (Cofork.ofπ f hf))
    (s : Fork (coyoneda.map u.op) (coyoneda.map v.op)) :
    liftT u v f hf hc s ≫ coyoneda.map f.op = s.ι := by
  ext W x
  exact (Cofork.IsColimit.desc' hc (s.ι.app W x) (fork_cond u v s W x)).2

end OMA.P49919

theorem OMA.solution : type_of% @OMA.S_mo_49919.main := by
  intro C _ Z X Y u v f hf ⟨hc⟩
  refine ⟨OMA.P49919.cond_eq u v f hf, ?_⟩
  have L : IsLimit (Fork.ofι (coyoneda.map f.op) (OMA.P49919.cond_eq u v f hf)) := by
    refine Fork.IsLimit.mk _ (fun s => OMA.P49919.liftT u v f hf hc s)
      (fun s => OMA.P49919.lift_fac u v f hf hc s) ?_
    intro s m hm
    ext W x
    apply Cofork.IsColimit.hom_ext hc
    have h1 := (Cofork.IsColimit.desc' hc (s.ι.app W x) (OMA.P49919.fork_cond u v s W x)).2
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hm W) x
    show f ≫ m.app W x = f ≫ (Cofork.IsColimit.desc' hc (s.ι.app W x) _).1
    exact h2.trans h1.symm
  exact ⟨⟨L⟩, mono_of_isLimit_fork L⟩
