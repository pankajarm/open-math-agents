import OMAStatements.S_mo_491710

open OMA.S_mo_491710

-- ============================================================================
-- Section 1: Basic castHom & IsBijective Helpers
-- ============================================================================

private lemma castHom_rfl {C : Cat} {A B : C.Obj} (f : C.Hom A B) :
    castHom (C := C) rfl rfl f = f := rfl

private lemma castHom_trans {C : Cat} {A B A' B' A'' B'' : C.Obj}
    (hA1 : A = A') (hB1 : B = B') (hA2 : A' = A'') (hB2 : B' = B'')
    (f : C.Hom A B) :
    castHom hA2 hB2 (castHom hA1 hB1 f) = castHom (hA1.trans hA2) (hB1.trans hB2) f := by
  cases hA1; cases hB1; cases hA2; cases hB2; rfl

private lemma castHom_eq_iff {C : Cat} {A B A' B' : C.Obj}
    (hA : A = A') (hB : B = B') (f : C.Hom A B) (g : C.Hom A' B') :
    castHom hA hB f = g ↔ f = castHom hA.symm hB.symm g := by
  cases hA; cases hB; rfl

private lemma castHom_comp {C : Cat} {A B D A' B' D' : C.Obj}
    (hA : A = A') (hB : B = B') (hD : D = D')
    (g : C.Hom B D) (f : C.Hom A B) :
    C.comp (castHom hB hD g) (castHom hA hB f) = castHom hA hD (C.comp g f) := by
  cases hA; cases hB; cases hD; rfl

private lemma castHom_id {C : Cat} {A A' : C.Obj} (hA : A = A') :
    castHom hA hA (C.id A) = C.id A' := by
  cases hA; rfl

private lemma isBijective_of_comm {α β γ δ : Type}
    {f : α → β} {g : γ → δ} {e1 : α → γ} {e2 : β → δ}
    (he1 : IsBijective e1) (he2 : IsBijective e2)
    (hcomm : ∀ a, e2 (f a) = g (e1 a)) :
    IsBijective f ↔ IsBijective g := by
  rcases he1 with ⟨e1i, h1l, h1r⟩
  rcases he2 with ⟨e2i, h2l, h2r⟩
  constructor
  · rintro ⟨fi, hfl, hfr⟩
    refine ⟨fun d => e1 (fi (e2i d)), fun c => ?_, fun d => ?_⟩
    · have h := hcomm (e1i c)
      rw [h1r] at h
      dsimp only
      rw [← h, h2l, hfl, h1r]
    · dsimp only
      rw [← hcomm, hfr, h2r]
  · rintro ⟨gi, hgl, hgr⟩
    refine ⟨fun b => e1i (gi (e2 b)), fun a => ?_, fun b => ?_⟩
    · dsimp only
      rw [hcomm, hgl, h1l]
    · have h := hcomm (e1i (gi (e2 b)))
      rw [h1r, hgr] at h
      have := congrArg e2i h
      rw [h2l, h2l] at this
      exact this

-- ============================================================================
-- Section 2: TypeCat Limits & Universal Property
-- ============================================================================

private def typeLimCone {K : Cat} (D : Diagram K TypeCat) : Cone D (typeLimObj D) where
  leg := fun k x => x.1 k
  comm := fun u => funext fun x => x.2 u

private lemma typeLimCone_isLimit {K : Cat} (D : Diagram K TypeCat) :
    IsLimitCone (typeLimCone D) := by
  intro W d
  refine ⟨fun w => ⟨fun k => d.leg k w, fun u => congrFun (d.comm u) w⟩, fun k => rfl, ?_⟩
  intro u' hu'
  funext w
  apply Subtype.ext
  funext k
  exact congrFun (hu' k) w

private lemma type_isLimitCone_iff {K : Cat} {D : Diagram K TypeCat} {L : Type} (c : Cone D L) :
    IsLimitCone c ↔ IsBijective (fun l : L => (⟨fun k => c.leg k l, fun u => congrFun (c.comm u) l⟩ : typeLimObj D)) := by
  let φ : L → typeLimObj D := fun l => ⟨fun k => c.leg k l, fun u => congrFun (c.comm u) l⟩
  constructor
  · intro hlim
    obtain ⟨ψ, hψ, huniq⟩ := hlim (typeLimObj D) (typeLimCone D)
    refine ⟨ψ, fun l => ?_, fun x => ?_⟩
    · have h1 : (fun _ : Unit => ψ (φ l)) = (fun _ : Unit => l) := by
        obtain ⟨u, _, hu⟩ := hlim Unit ⟨fun k _ => c.leg k l, fun u => funext fun _ => congrFun (c.comm u) l⟩
        have ha : (fun _ : Unit => ψ (φ l)) = u := hu _ (fun k => funext fun _ => congrFun (hψ k) (φ l))
        have hb : (fun _ : Unit => l) = u := hu _ (fun k => rfl)
        exact ha.trans hb.symm
      exact congrFun h1 ()
    · apply Subtype.ext
      funext k
      exact congrFun (hψ k) x
  · rintro ⟨ψ, hψl, hψr⟩ W d
    let u : W → L := fun w => ψ ⟨fun k => d.leg k w, fun u => congrFun (d.comm u) w⟩
    refine ⟨u, fun k => funext fun w => ?_, fun u' hu' => funext fun w => ?_⟩
    · exact congrFun (congrArg Subtype.val (hψr ⟨fun k => d.leg k w, fun u => congrFun (d.comm u) w⟩)) k
    · have h1 : φ (u' w) = ⟨fun k => d.leg k w, fun u => congrFun (d.comm u) w⟩ := by
        apply Subtype.ext; funext k; exact congrFun (hu' k) w
      exact (hψl (u' w)).symm.trans (congrArg ψ h1)

private lemma typeLimitPreserved_iff_res_bij {A B S : Cat} (f : Functor A B) (g : Functor B S) :
    TypeLimitPreserved f g ↔ ∀ p : Diagram S TypeCat, IsBijective (typeLimRes f (p.precomp g)) := by
  constructor
  · intro h p
    have hlim := h p (typeLimObj (p.precomp g)) (typeLimCone (p.precomp g)) (typeLimCone_isLimit _)
    exact (type_isLimitCone_iff _).mp hlim
  · intro h p L c hlim
    have hbij_c := (type_isLimitCone_iff c).mp hlim
    have hbij_res := h p
    rw [type_isLimitCone_iff]
    rcases hbij_c with ⟨ci, hcl, hcr⟩
    rcases hbij_res with ⟨ri, hrl, hrr⟩
    refine ⟨fun x => ci (ri x), fun l => ?_, fun x => ?_⟩
    · exact (congrArg ci (hrl ⟨fun k => c.leg k l, fun u => congrFun (c.comm u) l⟩)).trans (hcl l)
    · exact (congrArg (typeLimRes f (p.precomp g)) (hcr (ri x))).trans (hrr x)

-- ============================================================================
-- Section 3: Corollary 3.3.3.4 — Straightening of LeftFib S
-- ============================================================================

private def straighten {S : Cat} (E : LeftFib S) : Diagram S TypeCat where
  obj := fun s => { e : E.E.Obj // E.proj.obj e = s }
  map := fun {s₁ s₂} u x =>
    let L := E.lift x.1 (castHom x.2.symm rfl u)
    ⟨L.tgt, L.tgt_eq⟩
  map_id := fun s => funext fun ⟨e, he⟩ => by
    let Lid : OpLift E.proj e (castHom he.symm rfl (S.id s)) := {
      tgt := e
      tgt_eq := he
      mor := E.E.id e
      mor_eq := by
        rw [E.proj.map_id]
        cases he; rfl
    }
    have huniq := E.lift_uniq e (castHom he.symm rfl (S.id s)) Lid
    apply Subtype.ext
    exact (congrArg OpLift.tgt huniq).symm
  map_comp := fun {s₁ s₂ s₃} v u => funext fun ⟨e, he⟩ => by
    let L1 := E.lift e (castHom he.symm rfl u)
    let L2 := E.lift L1.tgt (castHom L1.tgt_eq.symm rfl v)
    let Lcomp : OpLift E.proj e (castHom he.symm rfl (S.comp v u)) := {
      tgt := L2.tgt
      tgt_eq := L2.tgt_eq
      mor := E.E.comp L2.mor L1.mor
      mor_eq := by
        rw [E.proj.map_comp]
        have h1 : E.proj.map L1.mor = castHom rfl L1.tgt_eq.symm (castHom he.symm rfl u) :=
          (castHom_eq_iff rfl L1.tgt_eq _ _).mp L1.mor_eq
        have h2 : E.proj.map L2.mor = castHom rfl L2.tgt_eq.symm (castHom L1.tgt_eq.symm rfl v) :=
          (castHom_eq_iff rfl L2.tgt_eq _ _).mp L2.mor_eq
        rw [h1, h2, castHom_trans, castHom_trans, castHom_comp, castHom_trans]
    }
    have huniq := E.lift_uniq e (castHom he.symm rfl (S.comp v u)) Lcomp
    apply Subtype.ext
    exact (congrArg OpLift.tgt huniq).symm

private def liftOverToLim {B S : Cat} (g : Functor B S) (E : LeftFib S)
    (σ : LiftOver g E) : typeLimObj ((straighten E).precomp g) :=
  ⟨fun b => ⟨σ.obj b, σ.obj_eq b⟩, fun {b₁ b₂} u => by
    let Lσ : OpLift E.proj (σ.obj b₁) (castHom (σ.obj_eq b₁).symm rfl (g.map u)) := {
      tgt := σ.obj b₂
      tgt_eq := σ.obj_eq b₂
      mor := σ.map u
      mor_eq := by
        have h := σ.map_proj u
        have h1 := (castHom_eq_iff (σ.obj_eq b₁) (σ.obj_eq b₂) _ _).mp h
        rw [h1, castHom_trans]
    }
    have huniq := E.lift_uniq (σ.obj b₁) (castHom (σ.obj_eq b₁).symm rfl (g.map u)) Lσ
    apply Subtype.ext
    exact (congrArg OpLift.tgt huniq).symm⟩

private lemma castHom_id_eq {S : Cat} {X Y : S.Obj} (h : X = Y) :
    castHom rfl h (S.id X) = castHom h.symm rfl (S.id Y) := by
  subst h; rfl

private lemma opLift_mor_eq_of_eq {E S : Cat} {p : Functor E S} {e₁ e₂ : E.Obj} {s : S.Obj}
    {u : S.Hom (p.obj e₁) s} {L₁ L₂ : OpLift p e₁ u} (h : L₁ = L₂)
    (ht1 : L₁.tgt = e₂) (ht2 : L₂.tgt = e₂) :
    castHom rfl ht1 L₁.mor = castHom rfl ht2 L₂.mor := by
  subst h; rfl

private lemma proj_map_castHom {E S : Cat} (p : Functor E S) {e₁ e₂ e₂' : E.Obj}
    (ht : e₂ = e₂') (m : E.Hom e₁ e₂) :
    p.map (castHom rfl ht m) = castHom rfl (congrArg p.obj ht) (p.map m) := by
  subst ht; rfl

private lemma liftOver_ext {B S : Cat} {g : Functor B S} {E : LeftFib S}
    {σ₁ σ₂ : LiftOver g E}
    (hobj : σ₁.obj = σ₂.obj)
    (hmap : ∀ {b₁ b₂ : B.Obj} (u : B.Hom b₁ b₂),
      castHom (congrFun hobj b₁) (congrFun hobj b₂) (σ₁.map u) = σ₂.map u) :
    σ₁ = σ₂ := by
  cases σ₁; cases σ₂; dsimp at hobj; subst hobj
  congr 1; funext b₁ b₂ u; exact hmap u

private def limToLiftOver {B S : Cat} (g : Functor B S) (E : LeftFib S)
    (x : typeLimObj ((straighten E).precomp g)) : LiftOver g E where
  obj := fun b => (x.1 b).1
  obj_eq := fun b => (x.1 b).2
  map := fun {b₁ b₂} u =>
    let L := E.lift (x.1 b₁).1 (castHom (x.1 b₁).2.symm rfl (g.map u))
    have htgt : L.tgt = (x.1 b₂).1 := congrArg Subtype.val (x.2 u)
    castHom rfl htgt L.mor
  map_id := fun b => by
    let Lid : OpLift E.proj (x.1 b).1 (castHom (x.1 b).2.symm rfl (g.map (B.id b))) := {
      tgt := (x.1 b).1
      tgt_eq := (x.1 b).2
      mor := E.E.id (x.1 b).1
      mor_eq := by
        rw [E.proj.map_id, g.map_id]
        exact castHom_id_eq (x.1 b).2
    }
    have huniq := E.lift_uniq (x.1 b).1 (castHom (x.1 b).2.symm rfl (g.map (B.id b))) Lid
    exact (opLift_mor_eq_of_eq huniq rfl (congrArg Subtype.val (x.2 (B.id b)))).symm
  map_comp := fun {b₁ b₂ b₃} v u => by
    let L1 := E.lift (x.1 b₁).1 (castHom (x.1 b₁).2.symm rfl (g.map u))
    let L2 := E.lift (x.1 b₂).1 (castHom (x.1 b₂).2.symm rfl (g.map v))
    have ht1 : L1.tgt = (x.1 b₂).1 := congrArg Subtype.val (x.2 u)
    have ht2 : L2.tgt = (x.1 b₃).1 := congrArg Subtype.val (x.2 v)
    let m : E.E.Hom (x.1 b₁).1 (x.1 b₃).1 := E.E.comp (castHom rfl ht2 L2.mor) (castHom rfl ht1 L1.mor)
    let Lcomp : OpLift E.proj (x.1 b₁).1 (castHom (x.1 b₁).2.symm rfl (g.map (B.comp v u))) := {
      tgt := (x.1 b₃).1
      tgt_eq := (x.1 b₃).2
      mor := m
      mor_eq := by
        rw [g.map_comp]
        have h1 : E.proj.map (castHom rfl ht1 L1.mor) =
            castHom rfl (x.1 b₂).2.symm (castHom (x.1 b₁).2.symm rfl (g.map u)) := by
          rw [proj_map_castHom E.proj ht1 L1.mor]
          have hL1 := (castHom_eq_iff rfl L1.tgt_eq _ _).mp L1.mor_eq
          rw [hL1, castHom_trans]
        have h2 : E.proj.map (castHom rfl ht2 L2.mor) =
            castHom rfl (x.1 b₃).2.symm (castHom (x.1 b₂).2.symm rfl (g.map v)) := by
          rw [proj_map_castHom E.proj ht2 L2.mor]
          have hL2 := (castHom_eq_iff rfl L2.tgt_eq _ _).mp L2.mor_eq
          rw [hL2, castHom_trans]
        change castHom rfl (x.1 b₃).2 (E.proj.map (E.E.comp (castHom rfl ht2 L2.mor) (castHom rfl ht1 L1.mor))) = _
        rw [E.proj.map_comp, h1, h2, castHom_trans, castHom_trans, castHom_comp, castHom_trans]
    }
    have huniq := E.lift_uniq (x.1 b₁).1 (castHom (x.1 b₁).2.symm rfl (g.map (B.comp v u))) Lcomp
    exact (opLift_mor_eq_of_eq huniq rfl (congrArg Subtype.val (x.2 (B.comp v u)))).symm
  map_proj := fun {b₁ b₂} u => by
    let L := E.lift (x.1 b₁).1 (castHom (x.1 b₁).2.symm rfl (g.map u))
    have htgt : L.tgt = (x.1 b₂).1 := congrArg Subtype.val (x.2 u)
    change castHom (x.1 b₁).2 (x.1 b₂).2 (E.proj.map (castHom rfl htgt L.mor)) = g.map u
    rw [proj_map_castHom E.proj htgt L.mor]
    have hL := (castHom_eq_iff rfl L.tgt_eq _ _).mp L.mor_eq
    rw [hL, castHom_trans, castHom_trans, castHom_trans, castHom_rfl]

private lemma liftOverToLim_bijective {B S : Cat} (g : Functor B S) (E : LeftFib S) :
    IsBijective (liftOverToLim g E) := by
  refine ⟨limToLiftOver g E, fun σ => ?_, fun x => rfl⟩
  refine liftOver_ext rfl ?_
  intro b₁ b₂ u
  let Lσ : OpLift E.proj (σ.obj b₁) (castHom (σ.obj_eq b₁).symm rfl (g.map u)) := {
    tgt := σ.obj b₂
    tgt_eq := σ.obj_eq b₂
    mor := σ.map u
    mor_eq := by
      have h1 := (castHom_eq_iff (σ.obj_eq b₁) (σ.obj_eq b₂) _ _).mp (σ.map_proj u)
      rw [h1, castHom_trans]
  }
  have huniq := E.lift_uniq (σ.obj b₁) (castHom (σ.obj_eq b₁).symm rfl (g.map u)) Lσ
  exact (opLift_mor_eq_of_eq huniq rfl _).symm

private lemma corollary_3_3_3_4 {S : Cat} (E : LeftFib S) :
    ∃ (St : Diagram S TypeCat),
      ∀ {A B : Cat} (f : Functor A B) (g : Functor B S),
        ∃ (toB : LiftOver g E → typeLimObj (St.precomp g))
          (toA : LiftOver (Functor.comp g f) E → typeLimObj (St.precomp (Functor.comp g f))),
          IsBijective toB ∧ IsBijective toA ∧
          ∀ σ : LiftOver g E, toA (σ.precomp f) = typeLimRes f (St.precomp g) (toB σ) :=
  ⟨straighten E, fun f g =>
    ⟨liftOverToLim g E, liftOverToLim (Functor.comp g f) E,
     liftOverToLim_bijective g E, liftOverToLim_bijective (Functor.comp g f) E,
     fun _ => rfl⟩⟩

-- ============================================================================
-- Section 4: Unstraightening (Grothendieck Construction) of `p : Diagram S TypeCat`
-- ============================================================================

private def unstraightenCat {S : Cat} (p : Diagram S TypeCat) : Cat where
  Obj := Σ s : S.Obj, p.obj s
  Hom := fun x y => { u : S.Hom x.1 y.1 // p.map u x.2 = y.2 }
  id := fun x => ⟨S.id x.1, congrFun (p.map_id x.1) x.2⟩
  comp := fun v u => ⟨S.comp v.1 u.1, by rw [p.map_comp]; exact (congrArg (p.map v.1) u.2).trans v.2⟩
  id_comp := fun f => Subtype.ext (S.id_comp f.1)
  comp_id := fun f => Subtype.ext (S.comp_id f.1)
  assoc := fun h g f => Subtype.ext (S.assoc h.1 g.1 f.1)

private def unstraighten {S : Cat} (p : Diagram S TypeCat) : LeftFib S where
  E := unstraightenCat p
  proj := {
    obj := Sigma.fst
    map := Subtype.val
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  lift := fun e {s} u => {
    tgt := ⟨s, p.map u e.2⟩
    tgt_eq := rfl
    mor := ⟨u, rfl⟩
    mor_eq := rfl
  }
  lift_uniq := fun e {s} u L => by
    have opLift_ext : ∀ {L₁ L₂ : OpLift { obj := Sigma.fst, map := Subtype.val, map_id := fun _ => rfl, map_comp := fun _ _ => rfl } e u}
        (htgt : L₁.tgt = L₂.tgt), castHom rfl htgt L₁.mor = L₂.mor → L₁ = L₂ := by
      intro L₁ L₂ htgt hmor; cases L₁; cases L₂; dsimp at htgt; subst htgt; dsimp [castHom] at hmor; subst hmor; rfl
    cases L with
    | mk tgt tgt_eq mor mor_eq =>
      cases tgt with
      | mk s' x' =>
        cases tgt_eq
        cases mor with
        | mk u' hu' =>
          have hu : u' = u := mor_eq
          subst hu
          refine opLift_ext (by dsimp; rw [hu']) (Subtype.ext ?_)
          have hp : ∀ {e₁ e₂ e₂' : (unstraightenCat p).Obj} (h : e₂ = e₂')
              (m : (unstraightenCat p).Hom e₁ e₂), (castHom rfl h m).1 = castHom rfl (congrArg Sigma.fst h) m.1 := by
            intro _ _ _ h m; subst h; rfl
          rw [hp]; rfl

private lemma elLiftToLim_aux {S : Cat} (p : Diagram S TypeCat)
    {s₁ s₂ s₁' s₂' : S.Obj} (e₁ : s₁ = s₁') (e₂ : s₂ = s₂')
    (y₁ : p.obj s₁) (y₂ : p.obj s₂)
    (u : S.Hom s₁ s₂) (u' : S.Hom s₁' s₂')
    (hproj : e₁ ▸ e₂ ▸ u = u') (hmap : p.map u y₁ = y₂) :
    p.map u' (cast (congrArg p.obj e₁) y₁) = cast (congrArg p.obj e₂) y₂ := by
  subst e₁; subst e₂; subst hproj; exact hmap

private def elLiftToLim {B S : Cat} (g : Functor B S) (p : Diagram S TypeCat)
    (σ : LiftOver g (unstraighten p)) : typeLimObj (p.precomp g) :=
  ⟨fun b => cast (congrArg p.obj (σ.obj_eq b)) (σ.obj b).2, fun {b₁ b₂} u =>
    elLiftToLim_aux p (σ.obj_eq b₁) (σ.obj_eq b₂) (σ.obj b₁).2 (σ.obj b₂).2
      (σ.map u).1 (g.map u) (σ.map_proj u) (σ.map u).2⟩

private def limToElLift {B S : Cat} (g : Functor B S) (p : Diagram S TypeCat)
    (x : typeLimObj (p.precomp g)) : LiftOver g (unstraighten p) where
  obj := fun b => ⟨g.obj b, x.1 b⟩
  obj_eq := fun _ => rfl
  map := fun u => ⟨g.map u, x.2 u⟩
  map_id := fun b => Subtype.ext (g.map_id b)
  map_comp := fun v u => Subtype.ext (g.map_comp v u)
  map_proj := fun _ => rfl

private lemma sigma_cast_eq {S : Cat} {p : Diagram S TypeCat}
    {s : S.Obj} (x : Σ s, p.obj s) (h : x.1 = s) :
    (⟨s, cast (congrArg p.obj h) x.2⟩ : Σ s, p.obj s) = x := by
  cases x; dsimp at h; subst h; rfl

private lemma elLiftToLim_bijective {B S : Cat} (g : Functor B S) (p : Diagram S TypeCat) :
    IsBijective (elLiftToLim g p) := by
  refine ⟨limToElLift g p, fun σ => ?_, fun x => Subtype.ext (funext fun _ => rfl)⟩
  have hobj : (limToElLift g p (elLiftToLim g p σ)).obj = σ.obj :=
    funext fun b => sigma_cast_eq (σ.obj b) (σ.obj_eq b)
  apply liftOver_ext hobj
  intro b₁ b₂ u
  apply Subtype.ext
  have h1 := (castHom_eq_iff (σ.obj_eq b₁) (σ.obj_eq b₂) _ _).mp (σ.map_proj u)
  have h2 : (castHom (congrFun hobj b₁) (congrFun hobj b₂)
      ((limToElLift g p (elLiftToLim g p σ)).map u)).1 =
      castHom (σ.obj_eq b₁).symm (σ.obj_eq b₂).symm (g.map u) := by
    exact (castHom_eq_iff (σ.obj_eq b₁) (σ.obj_eq b₂) _ _).mp (by
      have hp : ∀ {e₁ e₂ e₁' e₂' : (unstraighten p).E.Obj} (he1 : e₁ = e₁') (he2 : e₂ = e₂')
          (m : (unstraighten p).E.Hom e₁ e₂),
          (castHom he1 he2 m).1 = castHom (congrArg Sigma.fst he1) (congrArg Sigma.fst he2) m.1 := by
        intro _ _ _ _ he1 he2 m; subst he1; subst he2; rfl
      rw [hp]
      exact (castHom_trans _ _ _ _ _).trans (castHom_rfl _))
  exact h2.trans h1.symm

-- ============================================================================
-- Section 5: Three-Way Equivalence (HTT Lemma 5.1.5.4)
-- ============================================================================

private def corepDiagram {S : Cat} {C : LocSmallCat} (p : Diagram S C) (W : C.Obj) :
    Diagram S TypeCat where
  obj := fun s => C.Hom W (p.obj s)
  map := fun u h => C.comp (p.map u) h
  map_id := fun s => funext fun h => by rw [p.map_id, C.id_comp]; rfl
  map_comp := fun v u => funext fun h => by rw [p.map_comp, C.assoc]; rfl

private lemma three_way_equiv {A B S : Cat} (f : Functor A B) (g : Functor B S) :
    (CovariantEquiv f g ↔ AllCatLimitPreserved f g) ∧
    (AllCatLimitPreserved f g ↔ TypeLimitPreserved f g) := by
  have h13 : CovariantEquiv f g ↔ TypeLimitPreserved f g := by
    rw [typeLimitPreserved_iff_res_bij]
    constructor
    · intro hcov p
      have hbij := hcov (unstraighten p)
      exact (isBijective_of_comm (elLiftToLim_bijective g p)
        (elLiftToLim_bijective (Functor.comp g f) p) (fun _ => rfl)).mp hbij
    · intro hres E
      obtain ⟨St, hSt⟩ := corollary_3_3_3_4 E
      obtain ⟨toB, toA, htoB, htoA, hcomm⟩ := hSt f g
      exact (isBijective_of_comm htoB htoA hcomm).mpr (hres St)
  have h23 : AllCatLimitPreserved f g ↔ TypeLimitPreserved f g := by
    constructor
    · intro hall p L c hlim
      exact hall TypeCat p L c hlim
    · intro htype C p L c hlim W d
      let pW := corepDiagram p W
      let cW : Cone (pW.precomp g) (C.Hom W L) := {
        leg := fun b u => C.comp (c.leg b) u
        comm := fun u => funext fun h =>
          (C.assoc _ _ _).symm.trans (congrArg (fun t => C.comp t h) (c.comm u))
      }
      have hcW_lim : IsLimitCone cW := by
        rw [type_isLimitCone_iff]
        have h : ∀ x : typeLimObj (pW.precomp g),
            ∃ u : C.Hom W L, (∀ b, C.comp (c.leg b) u = x.1 b) ∧
              ∀ u', (∀ b, C.comp (c.leg b) u' = x.1 b) → u' = u :=
          fun x => hlim W ⟨x.1, x.2⟩
        refine ⟨fun x => Classical.choose (h x), fun u => ?_, fun x => ?_⟩
        · have hspec := Classical.choose_spec (h ⟨fun b => C.comp (c.leg b) u, fun v =>
            (C.assoc _ _ _).symm.trans (congrArg (fun t => C.comp t u) (c.comm v))⟩)
          exact (hspec.2 u (fun _ => rfl)).symm
        · apply Subtype.ext; funext b
          exact (Classical.choose_spec (h x)).1 b
      have hwh_lim : IsLimitCone (cW.whisker f) := htype pW (C.Hom W L) cW hcW_lim
      have hwh_bij := (type_isLimitCone_iff (cW.whisker f)).mp hwh_lim
      rcases hwh_bij with ⟨ψ, hψl, hψr⟩
      let x_d : typeLimObj ((pW.precomp g).precomp f) := ⟨d.leg, d.comm⟩
      refine ⟨ψ x_d, fun a => ?_, fun u' hu' => ?_⟩
      · exact congrFun (congrArg Subtype.val (hψr x_d)) a
      · have heq : (⟨fun a => C.comp (c.leg (f.obj a)) u', fun v =>
            (C.assoc _ _ _).symm.trans (congrArg (fun t => C.comp t u') (c.comm (f.map v)))⟩ :
              typeLimObj ((pW.precomp g).precomp f)) = x_d := by
          apply Subtype.ext; funext a; exact hu' a
        exact (hψl u').symm.trans (congrArg ψ heq)
  exact ⟨h13.trans h23.symm, h23⟩

-- ============================================================================
-- Section 6: Positive & Negative Benchmarks on the Walking Arrow `[1]`
-- ============================================================================

private lemma arrow_tf_false (u : arrowCat.Hom true false) : False := by
  cases u with
  | up h => cases h with | inl h1 => exact Bool.noConfusion h1 | inr h2 => exact Bool.noConfusion h2

private lemma bench_pos : CovariantEquiv arrowInit (Functor.id arrowCat) := by
  have h13 := (three_way_equiv arrowInit (Functor.id arrowCat)).1.trans
              (three_way_equiv arrowInit (Functor.id arrowCat)).2
  rw [h13, typeLimitPreserved_iff_res_bij]
  intro p
  let u01 : arrowCat.Hom false true := PLift.up (Or.inl rfl)
  refine ⟨fun y => ⟨fun b => match b with
    | false => y.1 ()
    | true => p.map u01 (y.1 ()), fun {b₁ b₂} u => ?_⟩, fun x => ?_, fun y => ?_⟩
  · cases b₁ with
    | false =>
      cases b₂ with
      | false =>
        have : u = arrowCat.id false := by cases u; rfl
        rw [this]
        exact congrFun (p.map_id false) (y.1 ())
      | true =>
        have : u = u01 := by cases u; rfl
        rw [this]
        rfl
    | true =>
      cases b₂ with
      | false =>
        exact False.elim (arrow_tf_false u)
      | true =>
        have : u = arrowCat.id true := by cases u; rfl
        rw [this]
        exact congrFun (p.map_id true) (p.map u01 (y.1 ()))
  · apply Subtype.ext
    funext b
    cases b with
    | false => rfl
    | true => exact x.2 u01
  · apply Subtype.ext
    funext u
    cases u; rfl

private lemma bench_neg : ¬ CovariantEquiv arrowTerm (Functor.id arrowCat) := by
  have h13 := (three_way_equiv arrowTerm (Functor.id arrowCat)).1.trans
              (three_way_equiv arrowTerm (Functor.id arrowCat)).2
  rw [h13, typeLimitPreserved_iff_res_bij]
  intro h
  let p : Diagram arrowCat TypeCat := {
    obj := fun b => match b with | false => Bool | true => Unit
    map := fun {b₁ b₂} u x => match b₁, b₂, u, x with
      | false, false, _, x => x
      | false, true, _, _ => ()
      | true, true, _, _ => ()
      | true, false, u, _ => False.elim (arrow_tf_false u)
    map_id := fun b => funext fun x => by cases b <;> cases x <;> rfl
    map_comp := fun {b₁ b₂ b₃} v u => funext fun x => by
      cases b₁ <;> cases b₂ <;> cases b₃
      · rfl
      · rfl
      · exact False.elim (arrow_tf_false v)
      · rfl
      · exact False.elim (arrow_tf_false u)
      · exact False.elim (arrow_tf_false u)
      · exact False.elim (arrow_tf_false v)
      · rfl
  }
  obtain ⟨ψ, hψl, _⟩ := h p
  let x1 : typeLimObj (p.precomp (Functor.id arrowCat)) :=
    ⟨fun b => match b with | false => false | true => (), fun {b₁ b₂} u => by
      cases b₁ <;> cases b₂
      · rfl
      · rfl
      · exact False.elim (arrow_tf_false u)
      · rfl⟩
  let x2 : typeLimObj (p.precomp (Functor.id arrowCat)) :=
    ⟨fun b => match b with | false => true | true => (), fun {b₁ b₂} u => by
      cases b₁ <;> cases b₂
      · rfl
      · rfl
      · exact False.elim (arrow_tf_false u)
      · rfl⟩
  have heq : typeLimRes arrowTerm (p.precomp (Functor.id arrowCat)) x1 =
      typeLimRes arrowTerm (p.precomp (Functor.id arrowCat)) x2 := by
    apply Subtype.ext; funext u; rfl
  have hx : x1 = x2 := by rw [← hψl x1, ← hψl x2, heq]
  have hf : false = true := congrFun (congrArg Subtype.val hx) false
  exact Bool.noConfusion hf

-- ============================================================================
-- Main Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_491710.main :=
  ⟨fun f g => three_way_equiv f g, fun E => corollary_3_3_3_4 E, bench_pos, bench_neg⟩
