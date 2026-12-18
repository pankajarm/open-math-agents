import OMAStatements.S_mo_415320

open OMA.S_mo_415320

namespace MO415320Proof

/-! ### Helper Lemmas for `OverEq` and Dependent Transports -/

private lemma overEq_refl {S : Cat} {a b : S.Obj} (f : S.Hom a b) :
    OverEq rfl rfl f f := rfl

private lemma overEq_symm {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} {ha : a₁ = a₂} {hb : b₁ = b₂}
    {f : S.Hom a₁ b₁} {g : S.Hom a₂ b₂} (h : OverEq ha hb f g) :
    OverEq ha.symm hb.symm g f := by
  cases ha; cases hb; exact h.symm

private lemma overEq_trans {S : Cat} {a₁ a₂ a₃ b₁ b₂ b₃ : S.Obj}
    {ha1 : a₁ = a₂} {hb1 : b₁ = b₂} {ha2 : a₂ = a₃} {hb2 : b₂ = b₃}
    {f₁ : S.Hom a₁ b₁} {f₂ : S.Hom a₂ b₂} {f₃ : S.Hom a₃ b₃}
    (h1 : OverEq ha1 hb1 f₁ f₂) (h2 : OverEq ha2 hb2 f₂ f₃) :
    OverEq (Eq.trans ha1 ha2) (Eq.trans hb1 hb2) f₁ f₃ := by
  cases ha1; cases hb1; cases ha2; cases hb2
  exact Eq.trans h1 h2

private lemma overEq_comp {S : Cat} {a₁ a₂ b₁ b₂ c₁ c₂ : S.Obj}
    {ha : a₁ = a₂} {hb : b₁ = b₂} {hc : c₁ = c₂}
    {g₁ : S.Hom b₁ c₁} {g₂ : S.Hom b₂ c₂} {f₁ : S.Hom a₁ b₁} {f₂ : S.Hom a₂ b₂}
    (hg : OverEq hb hc g₁ g₂) (hf : OverEq ha hb f₁ f₂) :
    OverEq ha hc (S.comp g₁ f₁) (S.comp g₂ f₂) := by
  cases ha; cases hb; cases hc
  dsimp only [OverEq] at hg hf ⊢
  rw [hg, hf]

private lemma overEq_of_eq {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} {ha : a₁ = a₂} {hb : b₁ = b₂}
    {f : S.Hom a₁ b₁} {g₁ g₂ : S.Hom a₂ b₂}
    (h1 : OverEq ha hb f g₁) (h2 : OverEq ha hb f g₂) : g₁ = g₂ := by
  cases ha; cases hb
  exact Eq.trans h1.symm h2

private lemma overEq_eq_left {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} {ha : a₁ = a₂} {hb : b₁ = b₂}
    {f₁ f₂ : S.Hom a₁ b₁} {g : S.Hom a₂ b₂}
    (h1 : OverEq ha hb f₁ g) (h2 : OverEq ha hb f₂ g) : f₁ = f₂ := by
  cases ha; cases hb
  exact Eq.trans h1 h2.symm

private def transportHom {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : S.Hom a₁ b₁) : S.Hom a₂ b₂ :=
  Eq.ndrec (motive := fun t => S.Hom a₂ t)
    (Eq.ndrec (motive := fun t => S.Hom t b₁) f ha) hb

private lemma transportHom_overEq {S : Cat} {a₁ a₂ b₁ b₂ : S.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : S.Hom a₁ b₁) : OverEq ha hb f (transportHom ha hb f) := rfl

private lemma overEq_comp_eq {S : Cat} {a₁ a₂ b₁ b₂ c₁ c₂ : S.Obj}
    {ha : a₁ = a₂} {hb : b₁ = b₂} {hc : c₁ = c₂}
    {g₁ : S.Hom b₁ c₁} {g₂ : S.Hom b₂ c₂} {f₁ : S.Hom a₁ b₁} {f₂ : S.Hom a₂ b₂}
    {k₁ : S.Hom a₁ c₁} {k₂ : S.Hom a₂ c₂}
    (hg : OverEq hb hc g₁ g₂) (hf : OverEq ha hb f₁ f₂) (hk : OverEq ha hc k₁ k₂)
    (hcomp : S.comp g₂ f₂ = k₂) : S.comp g₁ f₁ = k₁ := by
  cases ha; cases hb; cases hc
  dsimp only [OverEq] at hg hf hk
  rw [hg, hf, hk]
  exact hcomp

private lemma fiberHom_ext {E S : Cat} {p : Fun E S} {s : S.Obj} {x y : FiberObj p s}
    {f g : FiberHom p x y} (h : f.mor = g.mor) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private lemma map_ndrec {S : Cat} {P Q : BicartFib S} (H : BicartMor P Q) {s : S.Obj}
    {a : P.total.Obj} {w₁ w₂ : FiberObj P.proj s} (h : w₁ = w₂) (f : P.total.Hom a w₂.ob) :
    H.toFun.map (Eq.ndrec (motive := fun w => P.total.Hom a w.ob) f h.symm) =
      Eq.ndrec (motive := fun w => Q.total.Hom (H.toFun.obj a) ((fiberFun H s).obj w).ob)
        (H.toFun.map f) h.symm := by
  cases h; rfl

/-! ### Part 1: Pushforward-Pullback Adjunction `F(ψ) ⊣ G(ψ)` -/

private def pfFun {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s) :
    Fun (fiberCat P.proj s') (fiberCat P.proj s) where
  obj y := P.pfObj ψ y
  map {y₁ y₂} u :=
    let g : S.Hom (P.proj.obj (P.pfObj ψ y₁).ob) (P.proj.obj (P.pfObj ψ y₂).ob) :=
      transportHom (P.pfObj ψ y₁).over.symm (P.pfObj ψ y₂).over.symm (S.id s)
    have hcomp : S.comp g (P.proj.map (P.pfMor ψ y₁)) =
        P.proj.map (P.total.comp (P.pfMor ψ y₂) u.mor) := by
      rw [P.proj.map_comp]
      have h1 : OverEq (P.pfObj ψ y₁).over (P.pfObj ψ y₂).over g (S.id s) :=
        overEq_symm (transportHom_overEq _ _ _)
      have h2 : OverEq y₁.over (P.pfObj ψ y₁).over (P.proj.map (P.pfMor ψ y₁)) ψ := P.pfOver ψ y₁
      have h3 : OverEq y₁.over (P.pfObj ψ y₂).over
          (S.comp (P.proj.map (P.pfMor ψ y₂)) (P.proj.map u.mor)) (S.comp ψ (S.id s')) :=
        overEq_comp (P.pfOver ψ y₂) u.over
      have h3' : OverEq y₁.over (P.pfObj ψ y₂).over
          (S.comp (P.proj.map (P.pfMor ψ y₂)) (P.proj.map u.mor)) ψ := by
        rw [S.comp_id] at h3; exact h3
      exact overEq_comp_eq h1 h2 h3' (S.id_comp ψ)
    ⟨(P.pfCocart ψ y₁).factor (P.total.comp (P.pfMor ψ y₂) u.mor) g hcomp,
      ((P.pfCocart ψ y₁).factor_over _ _ _).symm ▸
        overEq_symm (transportHom_overEq _ _ _)⟩
  map_id y := by
    apply fiberHom_ext
    apply (P.pfCocart ψ y).factor_uniq
      (P.total.comp (P.pfMor ψ y) (P.total.id y.ob))
      (transportHom (P.pfObj ψ y).over.symm (P.pfObj ψ y).over.symm (S.id s))
    · exact (P.pfCocart ψ y).factor_comp _ _ _
    · exact (P.pfCocart ψ y).factor_over _ _ _
    · exact (P.total.id_comp _).trans (P.total.comp_id _).symm
    · have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
        intro u v h; cases h; rfl
      exact (P.proj.map_id _).trans (aux (P.pfObj ψ y).over)
  map_comp {y₁ y₂ y₃} v u := by
    apply fiberHom_ext
    let g₁₃ := transportHom (P.pfObj ψ y₁).over.symm (P.pfObj ψ y₃).over.symm (S.id s)
    apply (P.pfCocart ψ y₁).factor_uniq
      (P.total.comp (P.pfMor ψ y₃) (P.total.comp v.mor u.mor)) g₁₃
    · exact (P.pfCocart ψ y₁).factor_comp _ _ _
    · exact (P.pfCocart ψ y₁).factor_over _ _ _
    · exact (P.total.comp_assoc _ _ _).trans
        ((congrArg (P.total.comp _) ((P.pfCocart ψ y₁).factor_comp _ _ _)).trans
          ((P.total.comp_assoc _ _ _).symm.trans
            ((congrArg (fun w => P.total.comp w u.mor) ((P.pfCocart ψ y₂).factor_comp _ _ _)).trans
              (P.total.comp_assoc _ _ _))))
    · change P.proj.map (P.total.comp _ _) = g₁₃
      rw [P.proj.map_comp, (P.pfCocart ψ y₂).factor_over, (P.pfCocart ψ y₁).factor_over]
      exact overEq_comp_eq (overEq_symm (transportHom_overEq _ _ _))
        (overEq_symm (transportHom_overEq _ _ _))
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))

private def pbFun {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s) :
    Fun (fiberCat P.proj s) (fiberCat P.proj s') where
  obj x := P.pbObj ψ x
  map {x₁ x₂} u :=
    let g : S.Hom (P.proj.obj (P.pbObj ψ x₁).ob) (P.proj.obj (P.pbObj ψ x₂).ob) :=
      transportHom (P.pbObj ψ x₁).over.symm (P.pbObj ψ x₂).over.symm (S.id s')
    have hcomp : S.comp (P.proj.map (P.pbMor ψ x₂)) g =
        P.proj.map (P.total.comp u.mor (P.pbMor ψ x₁)) := by
      rw [P.proj.map_comp]
      have h1 : OverEq (P.pbObj ψ x₂).over x₂.over (P.proj.map (P.pbMor ψ x₂)) ψ := P.pbOver ψ x₂
      have h2 : OverEq (P.pbObj ψ x₁).over (P.pbObj ψ x₂).over g (S.id s') :=
        overEq_symm (transportHom_overEq _ _ _)
      have h3 : OverEq (P.pbObj ψ x₁).over x₂.over
          (S.comp (P.proj.map u.mor) (P.proj.map (P.pbMor ψ x₁))) (S.comp (S.id s) ψ) :=
        overEq_comp u.over (P.pbOver ψ x₁)
      have h3' : OverEq (P.pbObj ψ x₁).over x₂.over
          (S.comp (P.proj.map u.mor) (P.proj.map (P.pbMor ψ x₁))) ψ := by
        rw [S.id_comp] at h3; exact h3
      exact overEq_comp_eq h1 h2 h3' (S.comp_id ψ)
    ⟨(P.pbCart ψ x₂).factor (P.total.comp u.mor (P.pbMor ψ x₁)) g hcomp,
      ((P.pbCart ψ x₂).factor_over _ _ _).symm ▸
        overEq_symm (transportHom_overEq _ _ _)⟩
  map_id x := by
    apply fiberHom_ext
    apply (P.pbCart ψ x).factor_uniq
      (P.total.comp (P.total.id x.ob) (P.pbMor ψ x))
      (transportHom (P.pbObj ψ x).over.symm (P.pbObj ψ x).over.symm (S.id s'))
    · exact (P.pbCart ψ x).factor_comp _ _ _
    · exact (P.pbCart ψ x).factor_over _ _ _
    · exact (P.total.comp_id _).trans (P.total.id_comp _).symm
    · have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
        intro u v h; cases h; rfl
      exact (P.proj.map_id _).trans (aux (P.pbObj ψ x).over)
  map_comp {x₁ x₂ x₃} v u := by
    apply fiberHom_ext
    let g₁₃ := transportHom (P.pbObj ψ x₁).over.symm (P.pbObj ψ x₃).over.symm (S.id s')
    apply (P.pbCart ψ x₃).factor_uniq
      (P.total.comp (P.total.comp v.mor u.mor) (P.pbMor ψ x₁)) g₁₃
    · exact (P.pbCart ψ x₃).factor_comp _ _ _
    · exact (P.pbCart ψ x₃).factor_over _ _ _
    · exact (P.total.comp_assoc _ _ _).symm.trans
        ((congrArg (fun w => P.total.comp w _) ((P.pbCart ψ x₃).factor_comp _ _ _)).trans
          ((P.total.comp_assoc _ _ _).trans
            ((congrArg (P.total.comp v.mor) ((P.pbCart ψ x₂).factor_comp _ _ _)).trans
              (P.total.comp_assoc _ _ _).symm)))
    · change P.proj.map (P.total.comp _ _) = g₁₃
      rw [P.proj.map_comp, (P.pbCart ψ x₃).factor_over, (P.pbCart ψ x₂).factor_over]
      exact overEq_comp_eq (overEq_symm (transportHom_overEq _ _ _))
        (overEq_symm (transportHom_overEq _ _ _))
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s'))

private def pfPbAdj {S : Cat} (P : BicartFib S) {s' s : S.Obj} (ψ : S.Hom s' s) :
    Adjunction (pfFun P ψ) (pbFun P ψ) := by
  let F := pfFun P ψ
  let G := pbFun P ψ
  let unitApp : ∀ y : FiberObj P.proj s', FiberHom P.proj y (G.obj (F.obj y)) := fun y =>
    let g := transportHom y.over.symm (P.pbObj ψ (P.pfObj ψ y)).over.symm (S.id s')
    have hcomp : S.comp (P.proj.map (P.pbMor ψ (P.pfObj ψ y))) g = P.proj.map (P.pfMor ψ y) :=
      overEq_comp_eq (P.pbOver ψ (P.pfObj ψ y)) (overEq_symm (transportHom_overEq _ _ _))
        (P.pfOver ψ y) (S.comp_id ψ)
    ⟨(P.pbCart ψ (P.pfObj ψ y)).factor (P.pfMor ψ y) g hcomp,
      ((P.pbCart ψ (P.pfObj ψ y)).factor_over _ _ _).symm ▸
        overEq_symm (transportHom_overEq _ _ _)⟩
  let counitApp : ∀ x : FiberObj P.proj s, FiberHom P.proj (F.obj (G.obj x)) x := fun x =>
    let g := transportHom (P.pfObj ψ (P.pbObj ψ x)).over.symm x.over.symm (S.id s)
    have hcomp : S.comp g (P.proj.map (P.pfMor ψ (P.pbObj ψ x))) = P.proj.map (P.pbMor ψ x) :=
      overEq_comp_eq (overEq_symm (transportHom_overEq _ _ _)) (P.pfOver ψ (P.pbObj ψ x))
        (P.pbOver ψ x) (S.id_comp ψ)
    ⟨(P.pfCocart ψ (P.pbObj ψ x)).factor (P.pbMor ψ x) g hcomp,
      ((P.pfCocart ψ (P.pbObj ψ x)).factor_over _ _ _).symm ▸
        overEq_symm (transportHom_overEq _ _ _)⟩
  refine {
    unit := {
      app := unitApp
      naturality := fun {y₁ y₂} u => by
        apply fiberHom_ext
        let g := transportHom y₁.over.symm (P.pbObj ψ (P.pfObj ψ y₂)).over.symm (S.id s')
        apply (P.pbCart ψ (P.pfObj ψ y₂)).factor_uniq
          (P.total.comp (P.pfMor ψ y₂) u.mor) g
        · exact (P.total.comp_assoc _ _ _).symm.trans
            ((congrArg (fun v => P.total.comp v (unitApp y₁).mor)
              ((P.pbCart ψ (P.pfObj ψ y₂)).factor_comp _ _ _)).trans
              ((P.total.comp_assoc _ _ _).trans
                ((congrArg (P.total.comp (F.map u).mor)
                  ((P.pbCart ψ (P.pfObj ψ y₁)).factor_comp _ _ _)).trans
                  ((P.pfCocart ψ y₁).factor_comp _ _ _))))
        · exact (P.proj.map_comp _ _).trans
            (overEq_comp_eq (G.map (F.map u)).over (unitApp y₁).over
              (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s')))
        · exact (P.total.comp_assoc _ _ _).symm.trans
            (congrArg (fun v => P.total.comp v u.mor)
              ((P.pbCart ψ (P.pfObj ψ y₂)).factor_comp _ _ _))
        · exact (P.proj.map_comp _ _).trans
            (overEq_comp_eq (unitApp y₂).over u.over
              (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s')))
    }
    counit := {
      app := counitApp
      naturality := fun {x₁ x₂} u => by
        apply fiberHom_ext
        let g := transportHom (P.pfObj ψ (P.pbObj ψ x₁)).over.symm x₂.over.symm (S.id s)
        apply (P.pfCocart ψ (P.pbObj ψ x₁)).factor_uniq
          (P.total.comp u.mor (P.pbMor ψ x₁)) g
        · exact (P.total.comp_assoc _ _ _).trans
            (congrArg (P.total.comp u.mor)
              ((P.pfCocart ψ (P.pbObj ψ x₁)).factor_comp _ _ _))
        · exact (P.proj.map_comp _ _).trans
            (overEq_comp_eq u.over (counitApp x₁).over
              (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s)))
        · exact (P.total.comp_assoc _ _ _).trans
            ((congrArg (P.total.comp (counitApp x₂).mor)
              ((P.pfCocart ψ (P.pbObj ψ x₁)).factor_comp _ _ _)).trans
              ((P.total.comp_assoc _ _ _).symm.trans
                ((congrArg (fun v => P.total.comp v (G.map u).mor)
                  ((P.pfCocart ψ (P.pbObj ψ x₂)).factor_comp _ _ _)).trans
                  ((P.pbCart ψ x₂).factor_comp _ _ _))))
        · exact (P.proj.map_comp _ _).trans
            (overEq_comp_eq (counitApp x₂).over (F.map (G.map u)).over
              (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s)))
    }
    left_triangle := fun y => by
      apply fiberHom_ext
      let g := transportHom (P.pfObj ψ y).over.symm (P.pfObj ψ y).over.symm (S.id s)
      apply (P.pfCocart ψ y).factor_uniq (P.pfMor ψ y) g
      · exact (P.total.comp_assoc _ _ _).trans
          ((congrArg (P.total.comp _) ((P.pfCocart ψ y).factor_comp _ _ _)).trans
            ((P.total.comp_assoc _ _ _).symm.trans
              ((congrArg (fun u => P.total.comp u (unitApp y).mor)
                ((P.pfCocart ψ (P.pbObj ψ (P.pfObj ψ y))).factor_comp _ _ _)).trans
                ((P.pbCart ψ (P.pfObj ψ y)).factor_comp _ _ _))))
      · exact (P.proj.map_comp _ _).trans
          (overEq_comp_eq (counitApp (F.obj y)).over (F.map (unitApp y)).over
            (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s)))
      · exact P.total.id_comp _
      · have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
          intro u v h; cases h; rfl
        exact (P.proj.map_id _).trans (aux (P.pfObj ψ y).over)
    right_triangle := fun x => by
      apply fiberHom_ext
      let g := transportHom (P.pbObj ψ x).over.symm (P.pbObj ψ x).over.symm (S.id s')
      apply (P.pbCart ψ x).factor_uniq (P.pbMor ψ x) g
      · exact (P.total.comp_assoc _ _ _).symm.trans
          ((congrArg (fun u => P.total.comp u (unitApp (G.obj x)).mor)
            ((P.pbCart ψ x).factor_comp _ _ _)).trans
            ((P.total.comp_assoc _ _ _).trans
              ((congrArg (P.total.comp (counitApp x).mor)
                ((P.pbCart ψ (P.pfObj ψ (P.pbObj ψ x))).factor_comp _ _ _)).trans
                ((P.pfCocart ψ (P.pbObj ψ x)).factor_comp _ _ _))))
      · exact (P.proj.map_comp _ _).trans
          (overEq_comp_eq (G.map (counitApp x)).over (unitApp (G.obj x)).over
            (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s')))
      · exact P.total.comp_id _
      · have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
          intro u v h; cases h; rfl
        exact (P.proj.map_id _).trans (aux (P.pbObj ψ x).over)
  }

/-! ### Part 2: Counit Functor `(coun, eps)` and Uniqueness up to `NatIso` -/

private def pbTrans {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.Hom (P.pbObj a.hom x).ob (P.pbObj b.hom x).ob :=
  let g := transportHom (P.pbObj a.hom x).over.symm (P.pbObj b.hom x).over.symm α.mor
  have hcomp : S.comp (P.proj.map (P.pbMor b.hom x)) g = P.proj.map (P.pbMor a.hom x) :=
    overEq_comp_eq (P.pbOver b.hom x) (overEq_symm (transportHom_overEq _ _ _))
      (P.pbOver a.hom x) α.comm
  (P.pbCart b.hom x).factor (P.pbMor a.hom x) g hcomp

private lemma pbTrans_comp {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    {a b : SliceObj S s} (α : SliceHom a b) :
    P.total.comp (P.pbMor b.hom x) (pbTrans P x α) = P.pbMor a.hom x :=
  (P.pbCart b.hom x).factor_comp _ _ _

private lemma pbTrans_over {S : Cat} (P : BicartFib S) {s : S.Obj} (x : FiberObj P.proj s)
    {a b : SliceObj S s} (α : SliceHom a b) :
    OverEq (P.pbObj a.hom x).over (P.pbObj b.hom x).over (P.proj.map (pbTrans P x α)) α.mor := by
  dsimp only [pbTrans]
  rw [(P.pbCart b.hom x).factor_over]
  exact overEq_symm (transportHom_overEq _ _ _)

private def mkCounitFun {S : Cat} (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s) :
    Fun (sliceCat S s) (fiberCat P.proj s) where
  obj a := P.pfObj a.hom (P.pbObj a.hom x)
  map {a b} α :=
    let g := transportHom (P.pfObj a.hom (P.pbObj a.hom x)).over.symm
      (P.pfObj b.hom (P.pbObj b.hom x)).over.symm (S.id s)
    have hcomp : S.comp g (P.proj.map (P.pfMor a.hom (P.pbObj a.hom x))) =
        P.proj.map (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (pbTrans P x α)) := by
      rw [P.proj.map_comp]
      have h3 : OverEq (P.pbObj a.hom x).over (P.pfObj b.hom (P.pbObj b.hom x)).over
          (S.comp (P.proj.map (P.pfMor b.hom (P.pbObj b.hom x))) (P.proj.map (pbTrans P x α)))
          (S.comp b.hom α.mor) :=
        overEq_comp (P.pfOver b.hom (P.pbObj b.hom x)) (pbTrans_over P x α)
      rw [α.comm] at h3
      exact overEq_comp_eq (overEq_symm (transportHom_overEq _ _ _))
        (P.pfOver a.hom (P.pbObj a.hom x)) h3 (S.id_comp a.hom)
    ⟨(P.pfCocart a.hom (P.pbObj a.hom x)).factor
      (P.total.comp (P.pfMor b.hom (P.pbObj b.hom x)) (pbTrans P x α)) g hcomp, by
      rw [(P.pfCocart a.hom (P.pbObj a.hom x)).factor_over]
      exact overEq_symm (transportHom_overEq _ _ _)⟩
  map_id a := by
    have hpb_id : pbTrans P x ((sliceCat S s).id a) = P.total.id (P.pbObj a.hom x).ob := by
      apply (P.pbCart a.hom x).factor_uniq (P.pbMor a.hom x)
        (transportHom (P.pbObj a.hom x).over.symm (P.pbObj a.hom x).over.symm (S.id a.dom))
      · exact pbTrans_comp P x _
      · exact (P.pbCart a.hom x).factor_over _ _ _
      · exact P.total.comp_id _
      · rw [P.proj.map_id]
        have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
          intro u v h; cases h; rfl
        exact aux (P.pbObj a.hom x).over
    apply fiberHom_ext
    apply (P.pfCocart a.hom (P.pbObj a.hom x)).factor_uniq
      (P.total.comp (P.pfMor a.hom (P.pbObj a.hom x)) (pbTrans P x ((sliceCat S s).id a)))
      (transportHom (P.pfObj a.hom (P.pbObj a.hom x)).over.symm
        (P.pfObj a.hom (P.pbObj a.hom x)).over.symm (S.id s))
    · exact (P.pfCocart a.hom (P.pbObj a.hom x)).factor_comp _ _ _
    · exact (P.pfCocart a.hom (P.pbObj a.hom x)).factor_over _ _ _
    · exact (P.total.id_comp _).trans
        ((P.total.comp_id _).symm.trans (congrArg (P.total.comp _) hpb_id.symm))
    · have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
        intro u v h; cases h; rfl
      exact (P.proj.map_id _).trans (aux (P.pfObj a.hom (P.pbObj a.hom x)).over)
  map_comp {a b c} β α := by
    have hpb_comp : pbTrans P x ((sliceCat S s).comp β α) =
        P.total.comp (pbTrans P x β) (pbTrans P x α) := by
      let g := transportHom (P.pbObj a.hom x).over.symm (P.pbObj c.hom x).over.symm
        (S.comp β.mor α.mor)
      apply (P.pbCart c.hom x).factor_uniq (P.pbMor a.hom x) g
      · exact pbTrans_comp P x _
      · exact (P.pbCart c.hom x).factor_over _ _ _
      · rw [← P.total.comp_assoc, pbTrans_comp P x β, pbTrans_comp P x α]
      · rw [P.proj.map_comp]
        exact overEq_comp_eq (pbTrans_over P x β) (pbTrans_over P x α)
          (overEq_symm (transportHom_overEq _ _ _)) rfl
    apply fiberHom_ext
    let g := transportHom (P.pfObj a.hom (P.pbObj a.hom x)).over.symm
      (P.pfObj c.hom (P.pbObj c.hom x)).over.symm (S.id s)
    apply (P.pfCocart a.hom (P.pbObj a.hom x)).factor_uniq
      (P.total.comp (P.pfMor c.hom (P.pbObj c.hom x)) (pbTrans P x ((sliceCat S s).comp β α))) g
    · exact (P.pfCocart a.hom (P.pbObj a.hom x)).factor_comp _ _ _
    · exact (P.pfCocart a.hom (P.pbObj a.hom x)).factor_over _ _ _
    · exact (P.total.comp_assoc _ _ _).trans
        ((congrArg (P.total.comp _) ((P.pfCocart a.hom (P.pbObj a.hom x)).factor_comp _ _ _)).trans
          ((P.total.comp_assoc _ _ _).symm.trans
            ((congrArg (fun u => P.total.comp u (pbTrans P x α))
              ((P.pfCocart b.hom (P.pbObj b.hom x)).factor_comp _ _ _)).trans
              ((P.total.comp_assoc _ _ _).trans
                (congrArg (P.total.comp (P.pfMor c.hom (P.pbObj c.hom x))) hpb_comp.symm)))))
    · change P.proj.map (P.total.comp _ _) = g
      rw [P.proj.map_comp, (P.pfCocart b.hom (P.pbObj b.hom x)).factor_over,
        (P.pfCocart a.hom (P.pbObj a.hom x)).factor_over]
      exact overEq_comp_eq (overEq_symm (transportHom_overEq _ _ _))
        (overEq_symm (transportHom_overEq _ _ _))
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))

private def mkCounitEps {S : Cat} (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s) :
    NatTrans (mkCounitFun P s x) (Fun.const (sliceCat S s) (fiberCat P.proj s) x) where
  app a :=
    let g := transportHom (P.pfObj a.hom (P.pbObj a.hom x)).over.symm x.over.symm (S.id s)
    have hcomp : S.comp g (P.proj.map (P.pfMor a.hom (P.pbObj a.hom x))) =
        P.proj.map (P.pbMor a.hom x) :=
      overEq_comp_eq (overEq_symm (transportHom_overEq _ _ _))
        (P.pfOver a.hom (P.pbObj a.hom x)) (P.pbOver a.hom x) (S.id_comp a.hom)
    ⟨(P.pfCocart a.hom (P.pbObj a.hom x)).factor (P.pbMor a.hom x) g hcomp,
      ((P.pfCocart a.hom (P.pbObj a.hom x)).factor_over _ _ _).symm ▸
        overEq_symm (transportHom_overEq _ _ _)⟩
  naturality := fun {a b : SliceObj S s} (α : SliceHom a b) => by
    apply fiberHom_ext
    let g := transportHom (P.pfObj a.hom (P.pbObj a.hom x)).over.symm x.over.symm (S.id s)
    apply (P.pfCocart a.hom (P.pbObj a.hom x)).factor_uniq (P.pbMor a.hom x) g
    · exact (congrArg (fun u => P.total.comp u (P.pfMor a.hom (P.pbObj a.hom x)))
        (P.total.id_comp _)).trans ((P.pfCocart a.hom (P.pbObj a.hom x)).factor_comp _ _ _)
    · exact (congrArg P.proj.map (P.total.id_comp _)).trans
        ((P.pfCocart a.hom (P.pbObj a.hom x)).factor_over _ _ _)
    · exact (P.total.comp_assoc _ _ _).trans
        ((congrArg (P.total.comp _) ((P.pfCocart a.hom (P.pbObj a.hom x)).factor_comp _ _ _)).trans
          ((P.total.comp_assoc _ _ _).symm.trans
            ((congrArg (fun u => P.total.comp u (pbTrans P x α))
              ((P.pfCocart b.hom (P.pbObj b.hom x)).factor_comp _ _ _)).trans
              (pbTrans_comp P x α))))
    · have h1 : OverEq (P.pfObj b.hom (P.pbObj b.hom x)).over x.over
          (P.proj.map ((P.pfCocart b.hom (P.pbObj b.hom x)).factor (P.pbMor b.hom x)
            (transportHom (P.pfObj b.hom (P.pbObj b.hom x)).over.symm x.over.symm (S.id s))
            (overEq_comp_eq (overEq_symm (transportHom_overEq _ _ _))
              (P.pfOver b.hom (P.pbObj b.hom x)) (P.pbOver b.hom x) (S.id_comp b.hom)))) (S.id s) := by
        rw [(P.pfCocart b.hom (P.pbObj b.hom x)).factor_over]
        exact overEq_symm (transportHom_overEq _ _ _)
      exact (P.proj.map_comp _ _).trans
        (overEq_comp_eq h1 ((mkCounitFun P s x).map α).over
          (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s)))

private lemma mkCounit_isCounit {S : Cat} (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s) :
    IsCounitFunctor P s x (mkCounitFun P s x) (mkCounitEps P s x) := by
  refine ⟨fun _ => rfl, fun a => (P.pfCocart a.hom (P.pbObj a.hom x)).factor_comp _ _ _, ?_⟩
  intro a b α u hucomp huover
  have hu_eq : u = pbTrans P x α := by
    apply (P.pbCart b.hom x).factor_uniq (P.pbMor a.hom x)
      (transportHom (P.pbObj a.hom x).over.symm (P.pbObj b.hom x).over.symm α.mor)
    · exact hucomp
    · exact overEq_eq_left huover (overEq_symm (transportHom_overEq _ _ _))
    · exact pbTrans_comp P x α
    · exact (P.pbCart b.hom x).factor_over _ _ _
  rw [hu_eq]
  exact (P.pfCocart a.hom (P.pbObj a.hom x)).factor_comp _ _ _

private lemma counit_unique_iso {S : Cat} (P : BicartFib S) (s : S.Obj) (x : FiberObj P.proj s)
    (coun₁ : Fun (sliceCat S s) (fiberCat P.proj s))
    (eps₁ : NatTrans coun₁ (Fun.const (sliceCat S s) (fiberCat P.proj s) x))
    (coun₂ : Fun (sliceCat S s) (fiberCat P.proj s))
    (eps₂ : NatTrans coun₂ (Fun.const (sliceCat S s) (fiberCat P.proj s) x))
    (h₁ : IsCounitFunctor P s x coun₁ eps₁)
    (h₂ : IsCounitFunctor P s x coun₂ eps₂) :
    ∃ Φ : NatIso coun₁ coun₂,
      ∀ a, (fiberCat P.proj s).comp (eps₂.app a) (Φ.hom.app a) = eps₁.app a := by
  rcases h₁ with ⟨hobj₁, heps₁, hmap₁⟩
  rcases h₂ with ⟨hobj₂, heps₂, hmap₂⟩
  let eqObj : ∀ a : SliceObj S s, coun₁.obj a = coun₂.obj a := fun a =>
    Eq.trans (hobj₁ a) (hobj₂ a).symm
  let homApp : ∀ a : SliceObj S s, FiberHom P.proj (coun₁.obj a) (coun₂.obj a) := fun a =>
    Eq.ndrec (motive := fun w => FiberHom P.proj (coun₁.obj a) w)
      ((fiberCat P.proj s).id (coun₁.obj a)) (eqObj a)
  let invApp : ∀ a : SliceObj S s, FiberHom P.proj (coun₂.obj a) (coun₁.obj a) := fun a =>
    Eq.ndrec (motive := fun w => FiberHom P.proj w (coun₁.obj a))
      ((fiberCat P.proj s).id (coun₁.obj a)) (eqObj a)
  have hhom_inv : ∀ a, (fiberCat P.proj s).comp (homApp a) (invApp a) =
      (fiberCat P.proj s).id (coun₂.obj a) := by
    intro a
    have aux : ∀ {w₁ w₂ : FiberObj P.proj s} (e : w₁ = w₂),
        (fiberCat P.proj s).comp
          (Eq.ndrec (motive := fun w => FiberHom P.proj w₁ w) ((fiberCat P.proj s).id w₁) e)
          (Eq.ndrec (motive := fun w => FiberHom P.proj w w₁) ((fiberCat P.proj s).id w₁) e) =
        (fiberCat P.proj s).id w₂ := by
      intro w₁ w₂ e; cases e; exact (fiberCat P.proj s).id_comp _
    exact aux (eqObj a)
  have hinv_hom : ∀ a, (fiberCat P.proj s).comp (invApp a) (homApp a) =
      (fiberCat P.proj s).id (coun₁.obj a) := by
    intro a
    have aux : ∀ {w₁ w₂ : FiberObj P.proj s} (e : w₁ = w₂),
        (fiberCat P.proj s).comp
          (Eq.ndrec (motive := fun w => FiberHom P.proj w w₁) ((fiberCat P.proj s).id w₁) e)
          (Eq.ndrec (motive := fun w => FiberHom P.proj w₁ w) ((fiberCat P.proj s).id w₁) e) =
        (fiberCat P.proj s).id w₁ := by
      intro w₁ w₂ e; cases e; exact (fiberCat P.proj s).id_comp _
    exact aux (eqObj a)
  have hhom_pf : ∀ a, P.total.comp (homApp a).mor
      (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
        (P.pfMor a.hom (P.pbObj a.hom x)) (hobj₁ a).symm) =
      Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
        (P.pfMor a.hom (P.pbObj a.hom x)) (hobj₂ a).symm := by
    intro a
    have aux : ∀ {w₁ w₂ : FiberObj P.proj s}
        (h1 : w₁ = P.pfObj a.hom (P.pbObj a.hom x))
        (h2 : w₂ = P.pfObj a.hom (P.pbObj a.hom x)),
        P.total.comp
          (Eq.ndrec (motive := fun w => FiberHom P.proj w₁ w)
            ((fiberCat P.proj s).id w₁) (Eq.trans h1 h2.symm)).mor
          (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
            (P.pfMor a.hom (P.pbObj a.hom x)) h1.symm) =
        Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
          (P.pfMor a.hom (P.pbObj a.hom x)) h2.symm := by
      intro w₁ w₂ h1 h2; cases h1; cases h2; exact P.total.id_comp _
    exact aux (hobj₁ a) (hobj₂ a)
  have hnat : ∀ {a b : SliceObj S s} (α : SliceHom a b),
      (fiberCat P.proj s).comp (coun₂.map α) (homApp a) =
        (fiberCat P.proj s).comp (homApp b) (coun₁.map α) := by
    intro a b α
    apply fiberHom_ext
    have hcocart : CocartesianData P.proj
        (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
          (P.pfMor a.hom (P.pbObj a.hom x)) (hobj₁ a).symm) := by
      have aux : ∀ {w₁ w₂ : FiberObj P.proj s} (h : w₁ = w₂)
          (f : P.total.Hom (P.pbObj a.hom x).ob w₁.ob),
          CocartesianData P.proj f →
          CocartesianData P.proj
            (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob) f h) := by
        intro w₁ w₂ h f hf; cases h; exact hf
      exact aux (hobj₁ a).symm _ (P.pfCocart a.hom (P.pbObj a.hom x))
    let g := transportHom (coun₁.obj a).over.symm (coun₂.obj b).over.symm (S.id s)
    apply hcocart.factor_uniq
      (P.total.comp
        (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj b.hom x).ob w.ob)
          (P.pfMor b.hom (P.pbObj b.hom x)) (hobj₂ b).symm)
        (pbTrans P x α)) g
    · change P.total.comp (P.total.comp (coun₂.map α).mor (homApp a).mor) _ = _
      rw [P.total.comp_assoc, hhom_pf a]
      exact hmap₂ α (pbTrans P x α) (pbTrans_comp P x α) (pbTrans_over P x α)
    · change P.proj.map (P.total.comp (coun₂.map α).mor (homApp a).mor) = g
      rw [P.proj.map_comp]
      exact overEq_comp_eq (coun₂.map α).over (homApp a).over
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))
    · change P.total.comp (P.total.comp (homApp b).mor (coun₁.map α).mor) _ = _
      rw [P.total.comp_assoc, hmap₁ α (pbTrans P x α) (pbTrans_comp P x α) (pbTrans_over P x α),
        ← P.total.comp_assoc, hhom_pf b]
    · change P.proj.map (P.total.comp (homApp b).mor (coun₁.map α).mor) = g
      rw [P.proj.map_comp]
      exact overEq_comp_eq (homApp b).over (coun₁.map α).over
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))
  have hinv_nat : ∀ {a b : SliceObj S s} (α : SliceHom a b),
      (fiberCat P.proj s).comp (coun₁.map α) (invApp a) =
        (fiberCat P.proj s).comp (invApp b) (coun₂.map α) := by
    intro a b α
    calc (fiberCat P.proj s).comp (coun₁.map α) (invApp a)
        = (fiberCat P.proj s).comp ((fiberCat P.proj s).id (coun₁.obj b))
            ((fiberCat P.proj s).comp (coun₁.map α) (invApp a)) :=
          ((fiberCat P.proj s).id_comp _).symm
      _ = (fiberCat P.proj s).comp ((fiberCat P.proj s).comp (invApp b) (homApp b))
            ((fiberCat P.proj s).comp (coun₁.map α) (invApp a)) := by rw [hinv_hom b]
      _ = (fiberCat P.proj s).comp (invApp b)
            ((fiberCat P.proj s).comp ((fiberCat P.proj s).comp (homApp b) (coun₁.map α))
              (invApp a)) :=
            ((fiberCat P.proj s).comp_assoc _ _ _).trans
              (congrArg ((fiberCat P.proj s).comp (invApp b))
                ((fiberCat P.proj s).comp_assoc _ _ _).symm)
      _ = (fiberCat P.proj s).comp (invApp b)
            ((fiberCat P.proj s).comp ((fiberCat P.proj s).comp (coun₂.map α) (homApp a))
              (invApp a)) := by rw [← hnat α]
      _ = (fiberCat P.proj s).comp (invApp b)
            ((fiberCat P.proj s).comp (coun₂.map α)
              ((fiberCat P.proj s).comp (homApp a) (invApp a))) :=
            congrArg ((fiberCat P.proj s).comp (invApp b))
              ((fiberCat P.proj s).comp_assoc _ _ _)
      _ = (fiberCat P.proj s).comp (invApp b) (coun₂.map α) := by
            rw [hhom_inv a, (fiberCat P.proj s).comp_id]
  refine ⟨{ hom := ⟨homApp, hnat⟩, inv := ⟨invApp, hinv_nat⟩,
            hom_inv := hhom_inv, inv_hom := hinv_hom }, ?_⟩
  intro a
  apply fiberHom_ext
  have hcocart : CocartesianData P.proj
      (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
        (P.pfMor a.hom (P.pbObj a.hom x)) (hobj₁ a).symm) := by
    have aux : ∀ {w₁ w₂ : FiberObj P.proj s} (h : w₁ = w₂)
        (f : P.total.Hom (P.pbObj a.hom x).ob w₁.ob),
        CocartesianData P.proj f →
        CocartesianData P.proj
          (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob) f h) := by
      intro w₁ w₂ h f hf; cases h; exact hf
    exact aux (hobj₁ a).symm _ (P.pfCocart a.hom (P.pbObj a.hom x))
  let g := transportHom (coun₁.obj a).over.symm x.over.symm (S.id s)
  apply hcocart.factor_uniq (P.pbMor a.hom x) g
  · change P.total.comp (P.total.comp (eps₂.app a).mor (homApp a).mor) _ = _
    rw [P.total.comp_assoc, hhom_pf a]
    exact heps₂ a
  · change P.proj.map (P.total.comp (eps₂.app a).mor (homApp a).mor) = g
    rw [P.proj.map_comp]
    exact overEq_comp_eq (eps₂.app a).over (homApp a).over
      (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))
  · exact heps₁ a
  · exact overEq_eq_left (eps₁.app a).over (overEq_symm (transportHom_overEq _ _ _))

/-! ### Part 3: Equivalence Invariance & Canonical Uniqueness -/

private lemma overEq_inv_of_comp_id {S : Cat} {a b : S.Obj} (ha : a = b)
    (f : S.Hom a b) (g : S.Hom b a)
    (hfg : S.comp f g = S.id b)
    (hf : OverEq ha rfl f (S.id b)) :
    OverEq rfl ha g (S.id b) := by
  cases ha
  dsimp only [OverEq] at hf ⊢
  rw [hf, S.id_comp] at hfg
  exact hfg

private lemma overEq_inv_of_comp_id' {S : Cat} {a b : S.Obj} (ha : a = b)
    (f : S.Hom b a) (g : S.Hom a b)
    (hfg : S.comp g f = S.id b)
    (hf : OverEq rfl ha f (S.id b)) :
    OverEq ha rfl g (S.id b) := by
  cases ha
  dsimp only [OverEq] at hf ⊢
  rw [hf, S.comp_id] at hfg
  exact hfg

private def fiberEquiv {S : Cat} {P Q : BicartFib S} (E : BicartEquiv P Q) (s : S.Obj) :
    CatEquiv (fiberCat P.proj s) (fiberCat Q.proj s) where
  toFun := fiberFun E.toMor s
  invFun := fiberFun E.invMor s
  unitIso := {
    hom := {
      app := fun x => ⟨E.unitIso.hom.app x.ob, by
        have h1 := E.unit_over x.ob
        have h2 : OverEq x.over x.over (S.id (P.proj.obj x.ob)) (S.id s) := by
          have aux : ∀ {u v : S.Obj} (h : u = v), OverEq h h (S.id u) (S.id v) := by
            intro u v h; cases h; rfl
          exact aux x.over
        exact overEq_trans h1 h2⟩
      naturality := fun u => fiberHom_ext (E.unitIso.hom.naturality u.mor)
    }
    inv := {
      app := fun x => ⟨E.unitIso.inv.app x.ob, by
        have h1 := E.unit_over x.ob
        have hcomp : S.comp (P.proj.map (E.unitIso.inv.app x.ob))
            (P.proj.map (E.unitIso.hom.app x.ob)) = S.id (P.proj.obj x.ob) := by
          rw [← P.proj.map_comp, E.unitIso.inv_hom x.ob, P.proj.map_id]; rfl
        have hinv := overEq_inv_of_comp_id'
          (Eq.trans (E.invMor.comm_obj (E.toMor.toFun.obj x.ob)) (E.toMor.comm_obj x.ob))
          (P.proj.map (E.unitIso.hom.app x.ob)) (P.proj.map (E.unitIso.inv.app x.ob))
          hcomp h1
        have h2 : OverEq x.over x.over (S.id (P.proj.obj x.ob)) (S.id s) := by
          have aux : ∀ {u v : S.Obj} (h : u = v), OverEq h h (S.id u) (S.id v) := by
            intro u v h; cases h; rfl
          exact aux x.over
        exact overEq_trans hinv h2⟩
      naturality := fun u => fiberHom_ext (E.unitIso.inv.naturality u.mor)
    }
    hom_inv := fun x => fiberHom_ext (E.unitIso.hom_inv x.ob)
    inv_hom := fun x => fiberHom_ext (E.unitIso.inv_hom x.ob)
  }
  counitIso := {
    hom := {
      app := fun y => ⟨E.counitIso.hom.app y.ob, by
        have h1 := E.counit_over y.ob
        have h2 : OverEq y.over y.over (S.id (Q.proj.obj y.ob)) (S.id s) := by
          have aux : ∀ {u v : S.Obj} (h : u = v), OverEq h h (S.id u) (S.id v) := by
            intro u v h; cases h; rfl
          exact aux y.over
        exact overEq_trans h1 h2⟩
      naturality := fun u => fiberHom_ext (E.counitIso.hom.naturality u.mor)
    }
    inv := {
      app := fun y => ⟨E.counitIso.inv.app y.ob, by
        have h1 := E.counit_over y.ob
        have hcomp : S.comp (Q.proj.map (E.counitIso.hom.app y.ob))
            (Q.proj.map (E.counitIso.inv.app y.ob)) = S.id (Q.proj.obj y.ob) := by
          rw [← Q.proj.map_comp, E.counitIso.hom_inv y.ob, Q.proj.map_id]; rfl
        have hinv := overEq_inv_of_comp_id
          (Eq.trans (E.toMor.comm_obj (E.invMor.toFun.obj y.ob)) (E.invMor.comm_obj y.ob))
          (Q.proj.map (E.counitIso.hom.app y.ob)) (Q.proj.map (E.counitIso.inv.app y.ob))
          hcomp h1
        have h2 : OverEq y.over y.over (S.id (Q.proj.obj y.ob)) (S.id s) := by
          have aux : ∀ {u v : S.Obj} (h : u = v), OverEq h h (S.id u) (S.id v) := by
            intro u v h; cases h; rfl
          exact aux y.over
        exact overEq_trans hinv h2⟩
      naturality := fun u => fiberHom_ext (E.counitIso.inv.naturality u.mor)
    }
    hom_inv := fun y => fiberHom_ext (E.counitIso.hom_inv y.ob)
    inv_hom := fun y => fiberHom_ext (E.counitIso.inv_hom y.ob)
  }

private lemma part3_counit_iso {S : Cat} (P Q : BicartFib S) (E : BicartEquiv P Q)
    (s : S.Obj) (x : FiberObj P.proj s)
    (counP : Fun (sliceCat S s) (fiberCat P.proj s))
    (epsP : NatTrans counP (Fun.const (sliceCat S s) (fiberCat P.proj s) x))
    (counQ : Fun (sliceCat S s) (fiberCat Q.proj s))
    (epsQ : NatTrans counQ
      (Fun.const (sliceCat S s) (fiberCat Q.proj s) ((fiberFun E.toMor s).obj x)))
    (hP_coun : IsCounitFunctor P s x counP epsP)
    (hQ_coun : IsCounitFunctor Q s ((fiberFun E.toMor s).obj x) counQ epsQ) :
    ∃ Φ : NatIso (Fun.comp (fiberFun E.toMor s) counP) counQ,
      (∀ a : SliceObj S s,
        (fiberCat Q.proj s).comp (epsQ.app a) (Φ.hom.app a) =
          (fiberFun E.toMor s).map (epsP.app a)) ∧
      (∀ (Ψ : NatTrans (Fun.comp (fiberFun E.toMor s) counP) counQ),
        (∀ (a : SliceObj S s)
          (hP : counP.obj a = P.pfObj a.hom (P.pbObj a.hom x))
          (hQ : counQ.obj a = Q.pfObj a.hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)))
          (θ : Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob)
            (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).ob),
          Q.total.comp (Q.pbMor a.hom ((fiberFun E.toMor s).obj x)) θ =
            E.toMor.toFun.map (P.pbMor a.hom x) →
          OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
            (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).over
            (Q.proj.map θ) (S.id a.dom) →
          Q.total.comp (Ψ.app a).mor
            (Eq.ndrec
              (motive := fun w =>
                Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob)
                  ((fiberFun E.toMor s).obj w).ob)
              (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) hP.symm) =
          Q.total.comp
            (Eq.ndrec
              (motive := fun w =>
                Q.total.Hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x)).ob w.ob)
              (Q.pfMor a.hom (Q.pbObj a.hom ((fiberFun E.toMor s).obj x))) hQ.symm)
            θ) →
        ∀ a, Ψ.app a = Φ.hom.app a) := by
  rcases hP_coun with ⟨hobjP, hepsP, hmapP⟩
  rcases hQ_coun with ⟨hobjQ, hepsQ, hmapQ⟩
  let Es := fiberFun E.toMor s
  let y := Es.obj x
  -- Canonical cartesian comparison θ_a : E(P.pbObj a x) ≅ Q.pbObj a (E x)
  let θHom : ∀ a : SliceObj S s,
      Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob) (Q.pbObj a.hom y).ob := fun a =>
    let g := transportHom (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over).symm
      (Q.pbObj a.hom y).over.symm (S.id a.dom)
    have hcomp : S.comp (Q.proj.map (Q.pbMor a.hom y)) g =
        Q.proj.map (E.toMor.toFun.map (P.pbMor a.hom x)) := by
      have hEp : OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
          (Eq.trans (E.toMor.comm_obj _) x.over)
          (Q.proj.map (E.toMor.toFun.map (P.pbMor a.hom x))) a.hom :=
        overEq_trans (E.toMor.comm_map (P.pbMor a.hom x)) (P.pbOver a.hom x)
      exact overEq_comp_eq (Q.pbOver a.hom y) (overEq_symm (transportHom_overEq _ _ _))
        hEp (S.comp_id a.hom)
    (Q.pbCart a.hom y).factor (E.toMor.toFun.map (P.pbMor a.hom x)) g hcomp
  let θInv : ∀ a : SliceObj S s,
      Q.total.Hom (Q.pbObj a.hom y).ob (E.toMor.toFun.obj (P.pbObj a.hom x).ob) := fun a =>
    let g := transportHom (Q.pbObj a.hom y).over.symm
      (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over).symm (S.id a.dom)
    have hcomp : S.comp (Q.proj.map (E.toMor.toFun.map (P.pbMor a.hom x))) g =
        Q.proj.map (Q.pbMor a.hom y) := by
      have hEp : OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
          (Eq.trans (E.toMor.comm_obj _) x.over)
          (Q.proj.map (E.toMor.toFun.map (P.pbMor a.hom x))) a.hom :=
        overEq_trans (E.toMor.comm_map (P.pbMor a.hom x)) (P.pbOver a.hom x)
      exact overEq_comp_eq hEp (overEq_symm (transportHom_overEq _ _ _))
        (Q.pbOver a.hom y) (S.comp_id a.hom)
    (E.toMor.preserves_cart _ (P.pbCart a.hom x)).factor (Q.pbMor a.hom y) g hcomp
  have hθ_comp : ∀ a, Q.total.comp (Q.pbMor a.hom y) (θHom a) =
      E.toMor.toFun.map (P.pbMor a.hom x) := fun a => (Q.pbCart a.hom y).factor_comp _ _ _
  have hθ_over : ∀ a, OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
      (Q.pbObj a.hom y).over (Q.proj.map (θHom a)) (S.id a.dom) := fun a => by
    exact ((Q.pbCart a.hom y).factor_over _ _ _).symm ▸
      overEq_symm (transportHom_overEq _ _ _)
  have hθInv_comp : ∀ a, Q.total.comp (E.toMor.toFun.map (P.pbMor a.hom x)) (θInv a) =
      Q.pbMor a.hom y := fun a =>
    (E.toMor.preserves_cart _ (P.pbCart a.hom x)).factor_comp _ _ _
  have hθInv_over : ∀ a, OverEq (Q.pbObj a.hom y).over
      (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
      (Q.proj.map (θInv a)) (S.id a.dom) := fun a => by
    exact ((E.toMor.preserves_cart _ (P.pbCart a.hom x)).factor_over _ _ _).symm ▸
      overEq_symm (transportHom_overEq _ _ _)
  have hθ_hom_inv : ∀ a, Q.total.comp (θHom a) (θInv a) = Q.total.id (Q.pbObj a.hom y).ob := by
    intro a
    apply (Q.pbCart a.hom y).factor_uniq (Q.pbMor a.hom y)
      (transportHom (Q.pbObj a.hom y).over.symm (Q.pbObj a.hom y).over.symm (S.id a.dom))
    · rw [← Q.total.comp_assoc, hθ_comp a]; exact hθInv_comp a
    · rw [Q.proj.map_comp]
      exact overEq_comp_eq (hθ_over a) (hθInv_over a)
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id a.dom))
    · exact Q.total.comp_id _
    · rw [Q.proj.map_id]
      have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
        intro u v h; cases h; rfl
      exact aux (Q.pbObj a.hom y).over
  have hθ_inv_hom : ∀ a, Q.total.comp (θInv a) (θHom a) =
      Q.total.id (E.toMor.toFun.obj (P.pbObj a.hom x).ob) := by
    intro a
    let hEover := Eq.trans (E.toMor.comm_obj (P.pbObj a.hom x).ob) (P.pbObj a.hom x).over
    apply (E.toMor.preserves_cart _ (P.pbCart a.hom x)).factor_uniq
      (E.toMor.toFun.map (P.pbMor a.hom x)) (transportHom hEover.symm hEover.symm (S.id a.dom))
    · rw [← Q.total.comp_assoc, hθInv_comp a]; exact hθ_comp a
    · rw [Q.proj.map_comp]
      exact overEq_comp_eq (hθInv_over a) (hθ_over a)
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id a.dom))
    · exact Q.total.comp_id _
    · rw [Q.proj.map_id]
      have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
        intro u v h; cases h; rfl
      exact aux hEover
  -- Transported cocartesian lifts
  let pfP' : ∀ a : SliceObj S s,
      Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob) (Es.obj (counP.obj a)).ob := fun a =>
    Eq.ndrec (motive := fun w => Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob) (Es.obj w).ob)
      (E.toMor.toFun.map (P.pfMor a.hom (P.pbObj a.hom x))) (hobjP a).symm
  let pfQ' : ∀ a : SliceObj S s,
      Q.total.Hom (Q.pbObj a.hom y).ob (counQ.obj a).ob := fun a =>
    Eq.ndrec (motive := fun w => Q.total.Hom (Q.pbObj a.hom y).ob w.ob)
      (Q.pfMor a.hom (Q.pbObj a.hom y)) (hobjQ a).symm
  have hcocartP' : ∀ a, CocartesianData Q.proj (pfP' a) := fun a => by
    have aux : ∀ {w₁ w₂ : FiberObj P.proj s} (h : w₁ = w₂)
        (f : Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob) (Es.obj w₁).ob),
        CocartesianData Q.proj f →
        CocartesianData Q.proj
          (Eq.ndrec (motive := fun w => Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob) (Es.obj w).ob) f h) := by
      intro w₁ w₂ h f hf; cases h; exact hf
    exact aux (hobjP a).symm _ (E.toMor.preserves_cocart _ (P.pfCocart a.hom (P.pbObj a.hom x)))
  have hcocartQ' : ∀ a, CocartesianData Q.proj (pfQ' a) := fun a => by
    have aux : ∀ {w₁ w₂ : FiberObj Q.proj s} (h : w₁ = w₂)
        (f : Q.total.Hom (Q.pbObj a.hom y).ob w₁.ob),
        CocartesianData Q.proj f →
        CocartesianData Q.proj
          (Eq.ndrec (motive := fun w => Q.total.Hom (Q.pbObj a.hom y).ob w.ob) f h) := by
      intro w₁ w₂ h f hf; cases h; exact hf
    exact aux (hobjQ a).symm _ (Q.pfCocart a.hom (Q.pbObj a.hom y))
  have hpfP'_over : ∀ a, OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
      (Es.obj (counP.obj a)).over (Q.proj.map (pfP' a)) a.hom := fun a => by
    have aux : ∀ {w₁ w₂ : FiberObj P.proj s} (h : w₁ = w₂)
        (f : Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob) (Es.obj w₁).ob),
        OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over) (Es.obj w₁).over (Q.proj.map f) a.hom →
        OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over) (Es.obj w₂).over
          (Q.proj.map (Eq.ndrec (motive := fun w => Q.total.Hom (E.toMor.toFun.obj (P.pbObj a.hom x).ob) (Es.obj w).ob) f h)) a.hom := by
      intro w₁ w₂ h f hf; cases h; exact hf
    exact aux (hobjP a).symm _ (overEq_trans (E.toMor.comm_map _) (P.pfOver a.hom (P.pbObj a.hom x)))
  have hpfQ'_over : ∀ a, OverEq (Q.pbObj a.hom y).over (counQ.obj a).over
      (Q.proj.map (pfQ' a)) a.hom := fun a => by
    have aux : ∀ {w₁ w₂ : FiberObj Q.proj s} (h : w₁ = w₂)
        (f : Q.total.Hom (Q.pbObj a.hom y).ob w₁.ob),
        OverEq (Q.pbObj a.hom y).over w₁.over (Q.proj.map f) a.hom →
        OverEq (Q.pbObj a.hom y).over w₂.over
          (Q.proj.map (Eq.ndrec (motive := fun w => Q.total.Hom (Q.pbObj a.hom y).ob w.ob) f h)) a.hom := by
      intro w₁ w₂ h f hf; cases h; exact hf
    exact aux (hobjQ a).symm _ (Q.pfOver a.hom (Q.pbObj a.hom y))
  -- Define Φ.hom.app and Φ.inv.app
  let homApp : ∀ a : SliceObj S s, FiberHom Q.proj (Es.obj (counP.obj a)) (counQ.obj a) := fun a =>
    let g := transportHom (Es.obj (counP.obj a)).over.symm (counQ.obj a).over.symm (S.id s)
    have hcomp : S.comp g (Q.proj.map (pfP' a)) = Q.proj.map (Q.total.comp (pfQ' a) (θHom a)) := by
      rw [Q.proj.map_comp]
      have h3 : OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
          (counQ.obj a).over (S.comp (Q.proj.map (pfQ' a)) (Q.proj.map (θHom a)))
          (S.comp a.hom (S.id a.dom)) :=
        overEq_comp (hpfQ'_over a) (hθ_over a)
      rw [S.comp_id] at h3
      exact overEq_comp_eq (overEq_symm (transportHom_overEq _ _ _)) (hpfP'_over a) h3 (S.id_comp a.hom)
    ⟨(hcocartP' a).factor (Q.total.comp (pfQ' a) (θHom a)) g hcomp, by
      rw [(hcocartP' a).factor_over]
      exact overEq_symm (transportHom_overEq _ _ _)⟩
  let invApp : ∀ a : SliceObj S s, FiberHom Q.proj (counQ.obj a) (Es.obj (counP.obj a)) := fun a =>
    let g := transportHom (counQ.obj a).over.symm (Es.obj (counP.obj a)).over.symm (S.id s)
    have hcomp : S.comp g (Q.proj.map (pfQ' a)) = Q.proj.map (Q.total.comp (pfP' a) (θInv a)) := by
      rw [Q.proj.map_comp]
      have h3 : OverEq (Q.pbObj a.hom y).over (Es.obj (counP.obj a)).over
          (S.comp (Q.proj.map (pfP' a)) (Q.proj.map (θInv a))) (S.comp a.hom (S.id a.dom)) :=
        overEq_comp (hpfP'_over a) (hθInv_over a)
      rw [S.comp_id] at h3
      exact overEq_comp_eq (overEq_symm (transportHom_overEq _ _ _)) (hpfQ'_over a) h3 (S.id_comp a.hom)
    ⟨(hcocartQ' a).factor (Q.total.comp (pfP' a) (θInv a)) g hcomp, by
      rw [(hcocartQ' a).factor_over]
      exact overEq_symm (transportHom_overEq _ _ _)⟩
  have hhom_inv : ∀ a, (fiberCat Q.proj s).comp (homApp a) (invApp a) =
      (fiberCat Q.proj s).id (counQ.obj a) := by
    intro a
    apply fiberHom_ext
    let g := transportHom (counQ.obj a).over.symm (counQ.obj a).over.symm (S.id s)
    apply (hcocartQ' a).factor_uniq (pfQ' a) g
    · change Q.total.comp (Q.total.comp (homApp a).mor (invApp a).mor) (pfQ' a) = _
      rw [Q.total.comp_assoc, (hcocartQ' a).factor_comp, ← Q.total.comp_assoc,
        (hcocartP' a).factor_comp, Q.total.comp_assoc, hθ_hom_inv a, Q.total.comp_id]
    · change Q.proj.map (Q.total.comp (homApp a).mor (invApp a).mor) = g
      rw [Q.proj.map_comp]
      exact overEq_comp_eq (homApp a).over (invApp a).over
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))
    · exact Q.total.id_comp _
    · change Q.proj.map (Q.total.id _) = g
      rw [Q.proj.map_id]
      have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
        intro u v h; cases h; rfl
      exact aux (counQ.obj a).over
  have hinv_hom : ∀ a, (fiberCat Q.proj s).comp (invApp a) (homApp a) =
      (fiberCat Q.proj s).id (Es.obj (counP.obj a)) := by
    intro a
    apply fiberHom_ext
    let g := transportHom (Es.obj (counP.obj a)).over.symm (Es.obj (counP.obj a)).over.symm (S.id s)
    apply (hcocartP' a).factor_uniq (pfP' a) g
    · change Q.total.comp (Q.total.comp (invApp a).mor (homApp a).mor) (pfP' a) = _
      rw [Q.total.comp_assoc, (hcocartP' a).factor_comp, ← Q.total.comp_assoc,
        (hcocartQ' a).factor_comp, Q.total.comp_assoc, hθ_inv_hom a, Q.total.comp_id]
    · change Q.proj.map (Q.total.comp (invApp a).mor (homApp a).mor) = g
      rw [Q.proj.map_comp]
      exact overEq_comp_eq (invApp a).over (homApp a).over
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))
    · exact Q.total.id_comp _
    · change Q.proj.map (Q.total.id _) = g
      rw [Q.proj.map_id]
      have aux : ∀ {u v : S.Obj} (h : u = v), S.id u = transportHom h.symm h.symm (S.id v) := by
        intro u v h; cases h; rfl
      exact aux (Es.obj (counP.obj a)).over
  have hnat : ∀ {a b : SliceObj S s} (α : SliceHom a b),
      (fiberCat Q.proj s).comp (counQ.map α) (homApp a) =
        (fiberCat Q.proj s).comp (homApp b) (Es.map (counP.map α)) := by
    intro a b α
    -- Naturality of θ: Q.total.comp (pbTrans Q y α) (θHom a) = Q.total.comp (θHom b) (E(pbTrans P x α))
    have hθ_nat : Q.total.comp (pbTrans Q y α) (θHom a) =
        Q.total.comp (θHom b) (E.toMor.toFun.map (pbTrans P x α)) := by
      let g := transportHom (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over).symm
        (Q.pbObj b.hom y).over.symm α.mor
      apply (Q.pbCart b.hom y).factor_uniq (E.toMor.toFun.map (P.pbMor a.hom x)) g
      · rw [← Q.total.comp_assoc, pbTrans_comp Q y α, hθ_comp a]
      · rw [Q.proj.map_comp]
        exact overEq_comp_eq (pbTrans_over Q y α) (hθ_over a)
          (overEq_symm (transportHom_overEq _ _ _)) (S.comp_id α.mor)
      · rw [← Q.total.comp_assoc, hθ_comp b]
        exact (E.toMor.toFun.map_comp _ _).symm.trans
          (congrArg E.toMor.toFun.map (pbTrans_comp P x α))
      · rw [Q.proj.map_comp]
        have hEp : OverEq (Eq.trans (E.toMor.comm_obj _) (P.pbObj a.hom x).over)
            (Eq.trans (E.toMor.comm_obj _) (P.pbObj b.hom x).over)
            (Q.proj.map (E.toMor.toFun.map (pbTrans P x α))) α.mor :=
          overEq_trans (E.toMor.comm_map _) (pbTrans_over P x α)
        exact overEq_comp_eq (hθ_over b) hEp
          (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp α.mor)
    have hpf : ∀ c : SliceObj S s,
        E.toMor.toFun.map
          (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj c.hom x).ob w.ob)
            (P.pfMor c.hom (P.pbObj c.hom x)) (hobjP c).symm) = pfP' c := fun c =>
      map_ndrec E.toMor (hobjP c) (P.pfMor c.hom (P.pbObj c.hom x))
    have hEmap : Q.total.comp (Es.map (counP.map α)).mor (pfP' a) =
        Q.total.comp (pfP' b) (E.toMor.toFun.map (pbTrans P x α)) := by
      have h := congrArg E.toMor.toFun.map
        (hmapP α (pbTrans P x α) (pbTrans_comp P x α) (pbTrans_over P x α))
      rw [E.toMor.toFun.map_comp, E.toMor.toFun.map_comp] at h
      exact (congrArg (Q.total.comp (E.toMor.toFun.map (counP.map α).mor)) (hpf a).symm).trans
        (h.trans (congrArg (fun u => Q.total.comp u (E.toMor.toFun.map (pbTrans P x α))) (hpf b)))
    apply fiberHom_ext
    let g := transportHom (Es.obj (counP.obj a)).over.symm (counQ.obj b).over.symm (S.id s)
    apply (hcocartP' a).factor_uniq (Q.total.comp (pfQ' b) (Q.total.comp (pbTrans Q y α) (θHom a))) g
    · change Q.total.comp (Q.total.comp (counQ.map α).mor (homApp a).mor) (pfP' a) = _
      rw [Q.total.comp_assoc, (hcocartP' a).factor_comp, ← Q.total.comp_assoc,
        hmapQ α (pbTrans Q y α) (pbTrans_comp Q y α) (pbTrans_over Q y α), Q.total.comp_assoc]
    · change Q.proj.map (Q.total.comp (counQ.map α).mor (homApp a).mor) = g
      rw [Q.proj.map_comp]
      exact overEq_comp_eq (counQ.map α).over (homApp a).over
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))
    · change Q.total.comp (Q.total.comp (homApp b).mor (Es.map (counP.map α)).mor) (pfP' a) = _
      rw [Q.total.comp_assoc, hEmap, ← Q.total.comp_assoc, (hcocartP' b).factor_comp,
        Q.total.comp_assoc, hθ_nat]
    · change Q.proj.map (Q.total.comp (homApp b).mor (Es.map (counP.map α)).mor) = g
      rw [Q.proj.map_comp]
      exact overEq_comp_eq (homApp b).over (Es.map (counP.map α)).over
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))
  have hinv_nat : ∀ {a b : SliceObj S s} (α : SliceHom a b),
      (fiberCat Q.proj s).comp (Es.map (counP.map α)) (invApp a) =
        (fiberCat Q.proj s).comp (invApp b) (counQ.map α) := by
    intro a b α
    calc (fiberCat Q.proj s).comp (Es.map (counP.map α)) (invApp a)
        = (fiberCat Q.proj s).comp ((fiberCat Q.proj s).id (Es.obj (counP.obj b)))
            ((fiberCat Q.proj s).comp (Es.map (counP.map α)) (invApp a)) :=
          ((fiberCat Q.proj s).id_comp _).symm
      _ = (fiberCat Q.proj s).comp ((fiberCat Q.proj s).comp (invApp b) (homApp b))
            ((fiberCat Q.proj s).comp (Es.map (counP.map α)) (invApp a)) := by rw [hinv_hom b]
      _ = (fiberCat Q.proj s).comp (invApp b)
            ((fiberCat Q.proj s).comp ((fiberCat Q.proj s).comp (homApp b) (Es.map (counP.map α)))
              (invApp a)) :=
            ((fiberCat Q.proj s).comp_assoc _ _ _).trans
              (congrArg ((fiberCat Q.proj s).comp (invApp b))
                ((fiberCat Q.proj s).comp_assoc _ _ _).symm)
      _ = (fiberCat Q.proj s).comp (invApp b)
            ((fiberCat Q.proj s).comp ((fiberCat Q.proj s).comp (counQ.map α) (homApp a))
              (invApp a)) := by rw [← hnat α]
      _ = (fiberCat Q.proj s).comp (invApp b)
            ((fiberCat Q.proj s).comp (counQ.map α)
              ((fiberCat Q.proj s).comp (homApp a) (invApp a))) :=
            congrArg ((fiberCat Q.proj s).comp (invApp b))
              ((fiberCat Q.proj s).comp_assoc _ _ _)
      _ = (fiberCat Q.proj s).comp (invApp b) (counQ.map α) := by
            rw [hhom_inv a, (fiberCat Q.proj s).comp_id]
  refine ⟨{ hom := ⟨homApp, hnat⟩, inv := ⟨invApp, hinv_nat⟩,
            hom_inv := hhom_inv, inv_hom := hinv_hom }, ?_, ?_⟩
  · intro a
    apply fiberHom_ext
    let g := transportHom (Es.obj (counP.obj a)).over.symm y.over.symm (S.id s)
    apply (hcocartP' a).factor_uniq (E.toMor.toFun.map (P.pbMor a.hom x)) g
    · change Q.total.comp (Q.total.comp (epsQ.app a).mor (homApp a).mor) (pfP' a) = _
      rw [Q.total.comp_assoc, (hcocartP' a).factor_comp, ← Q.total.comp_assoc, hepsQ a]
      exact hθ_comp a
    · change Q.proj.map (Q.total.comp (epsQ.app a).mor (homApp a).mor) = g
      rw [Q.proj.map_comp]
      exact overEq_comp_eq (epsQ.app a).over (homApp a).over
        (overEq_symm (transportHom_overEq _ _ _)) (S.id_comp (S.id s))
    · have h := congrArg E.toMor.toFun.map (hepsP a)
      rw [E.toMor.toFun.map_comp] at h
      have hpf : E.toMor.toFun.map
          (Eq.ndrec (motive := fun w => P.total.Hom (P.pbObj a.hom x).ob w.ob)
            (P.pfMor a.hom (P.pbObj a.hom x)) (hobjP a).symm) = pfP' a := by
        dsimp only [pfP', Es]
        exact map_ndrec E.toMor (hobjP a) (P.pfMor a.hom (P.pbObj a.hom x))
      exact (congrArg (Q.total.comp (E.toMor.toFun.map (epsP.app a).mor)) hpf.symm).trans h
    · exact overEq_eq_left (Es.map (epsP.app a)).over (overEq_symm (transportHom_overEq _ _ _))
  · intro Ψ hΨ a
    apply fiberHom_ext
    let g := transportHom (Es.obj (counP.obj a)).over.symm (counQ.obj a).over.symm (S.id s)
    apply (hcocartP' a).factor_uniq (Q.total.comp (pfQ' a) (θHom a)) g
    · exact hΨ a (hobjP a) (hobjQ a) (θHom a) (hθ_comp a) (hθ_over a)
    · exact overEq_eq_left (Ψ.app a).over (overEq_symm (transportHom_overEq _ _ _))
    · exact (hcocartP' a).factor_comp _ _ _
    · exact (hcocartP' a).factor_over _ _ _

end MO415320Proof

theorem OMA.solution : type_of% @OMA.S_mo_415320.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S P s' s ψ
    exact ⟨MO415320Proof.pfFun P ψ, MO415320Proof.pbFun P ψ,
      fun _ => rfl, fun _ => rfl, ⟨MO415320Proof.pfPbAdj P ψ⟩⟩
  · intro S P s x
    exact ⟨⟨MO415320Proof.mkCounitFun P s x, MO415320Proof.mkCounitEps P s x,
            MO415320Proof.mkCounit_isCounit P s x⟩,
           fun coun₁ eps₁ coun₂ eps₂ h₁ h₂ =>
            MO415320Proof.counit_unique_iso P s x coun₁ eps₁ coun₂ eps₂ h₁ h₂⟩
  · intro S P Q E s x counP epsP counQ epsQ hP hQ
    exact ⟨⟨MO415320Proof.fiberEquiv E s, rfl⟩,
           MO415320Proof.part3_counit_iso P Q E s x counP epsP counQ epsQ hP hQ⟩
