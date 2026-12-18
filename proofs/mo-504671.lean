import OMAStatements.S_mo_504671

open OMA.S_mo_504671

namespace OMA_mo_504671

universe u u₁ u₂ u₃

-- ============================================================================
-- Section 0: Basic Extensionality & HEq Helpers
-- ============================================================================

private lemma functor_ext {C : SmallCat.{u₁}} {D : SmallCat.{u₂}}
    {F G : CatFunctor C D} (hobj : F.obj = G.obj)
    (hmap : ∀ {X Y} (f : C.Hom X Y), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G; dsimp at hobj hmap; subst hobj
  congr; funext X Y f; exact eq_of_heq (hmap f)

private lemma sigma_heq {α : Type u₁} {β : α → Type u₂}
    {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (ha : a₁ = a₂) (hb : HEq b₁ b₂) : (⟨a₁, b₁⟩ : Sigma β) = ⟨a₂, b₂⟩ := by
  cases ha; cases eq_of_heq hb; rfl

private lemma reidx_heq {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) : HEq (C.reidx hX hY f) f := by
  cases hX; cases hY; rfl

private lemma map_heq {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} (G : CatFunctor C D)
    {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂} (hf : HEq f₁ f₂) :
    HEq (G.map f₁) (G.map f₂) := by
  cases hX; cases hY; cases eq_of_heq hf; rfl

private lemma comp_heq {C : SmallCat.{u}} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    {g₁ : C.Hom Y₁ Z₁} {g₂ : C.Hom Y₂ Z₂} {f₁ : C.Hom X₁ Y₁} {f₂ : C.Hom X₂ Y₂}
    (hg : HEq g₁ g₂) (hf : HEq f₁ f₂) :
    HEq (C.comp g₁ f₁) (C.comp g₂ f₂) := by
  cases hX; cases hY; cases hZ; cases eq_of_heq hg; cases eq_of_heq hf; rfl

private lemma isIso_reidx {C : SmallCat.{u}} {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) :
    C.IsIso (C.reidx hX hY f) ↔ C.IsIso f := by
  cases hX; cases hY; exact Iff.rfl

private lemma isIso_id (C : SmallCat.{u}) (X : C.Obj) : C.IsIso (C.id X) :=
  ⟨C.id X, C.id_comp _, C.id_comp _⟩

private lemma isCoCartesian_reidx {E : SmallCat.{u₁}} {B : SmallCat.{u₂}}
    (p : CatFunctor E B) {x y y' : E.Obj} (hy : y = y') (f : E.Hom x y) :
    IsCoCartesian p (E.reidx rfl hy f) ↔ IsCoCartesian p f := by
  cases hy; exact Iff.rfl

-- ============================================================================
-- Section 1: Part (3) — Composition of CoCartesian Fibrations & ∫_B F
-- ============================================================================

private lemma comp_isCoCartesian {E : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    (p : CatFunctor E D) (q : CatFunctor D B)
    {x y : E.Obj} (f : E.Hom x y)
    (hf : IsCoCartesian p f) (hpf : IsCoCartesian q (p.map f)) :
    IsCoCartesian (CatFunctor.comp q p) f := by
  intro z g v hv
  have hq := hpf (p.obj z) (p.map g) v hv
  rcases hq.1 with ⟨w, hwf, hqw⟩
  have hp := hf z g w hwf
  rcases hp.1 with ⟨h, hhf, hph⟩
  refine ⟨⟨h, hhf, by change q.map (p.map h) = v; rw [hph, hqw]⟩, ?_⟩
  intro h₁ h₂ hh₁ hp₁ hh₂ hp₂
  have hw₁ : p.map h₁ = w :=
    hq.2 (p.map h₁) w (by rw [← p.map_comp, hh₁]) hp₁ hwf hqw
  have hw₂ : p.map h₂ = w :=
    hq.2 (p.map h₂) w (by rw [← p.map_comp, hh₂]) hp₂ hwf hqw
  exact hp.2 h₁ h₂ hh₁ hw₁ hh₂ hw₂

private lemma comp_isCoCartesianFibration {E : SmallCat.{u₁}} {D : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    (p : CatFunctor E D) (q : CatFunctor D B)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (CatFunctor.comp q p) := by
  intro x b u
  rcases hq (p.obj x) b u with ⟨d, hd, w, hqw, hw_cc⟩
  rcases hp x d w with ⟨y, hy, f, hpf, hf_cc⟩
  refine ⟨y, by change q.obj (p.obj y) = b; rw [hy, hd], f, ?_, ?_⟩
  · have hstep : ∀ {d₁ : D.Obj} (h₁ : d₁ = d) (w₁ : D.Hom (p.obj x) d₁),
        D.reidx rfl h₁ w₁ = w →
        B.reidx rfl (congrArg q.obj h₁ |>.trans hd) (q.map w₁) = u := by
      intro d₁ h₁ w₁ hw₁
      cases h₁
      have hw₁' : w₁ = w := hw₁
      rw [hw₁']
      exact hqw
    exact hstep hy (p.map f) hpf
  · apply comp_isCoCartesian p q f hf_cc
    have hstep : ∀ {d₁ : D.Obj} (h₁ : d₁ = d) (w₁ : D.Hom (p.obj x) d₁),
        D.reidx rfl h₁ w₁ = w → IsCoCartesian q w₁ := by
      intro d₁ h₁ w₁ hw₁
      cases h₁
      have hw₁' : w₁ = w := hw₁
      rw [hw₁']
      exact hw_cc
    exact hstep hy (p.map f) hpf

private lemma grothendieck_isCoCartesian_iff {B : SmallCat.{u₁}}
    (F : CatFunctor B (CatCat.{u}))
    {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q) :
    IsCoCartesian (Grothendieck.proj F) α ↔ (F.obj q.1).IsIso α.2 := by
  cases p with | mk b x =>
  cases q with | mk b' y =>
  cases α with | mk u φ =>
  dsimp only
  constructor
  · intro hcc
    let r : (Grothendieck F).Obj := ⟨b', (F.map u).down.obj x⟩
    let γ : (Grothendieck F).Hom ⟨b, x⟩ r := ⟨u, (F.obj b').id ((F.map u).down.obj x)⟩
    have hv : B.comp (B.id b') u = u := B.id_comp u
    rcases (hcc r γ (B.id b') hv).1 with ⟨h, hhα, hph⟩
    cases h with | mk v ψ =>
    dsimp only [Grothendieck.proj] at hph
    subst hph
    have hid : (F.map (B.id b')).down = CatFunctor.id (F.obj b') :=
      congrArg ULift.down (F.map_id b')
    have hdom : (F.map (B.id b')).down.obj y = y :=
      congrArg (fun G => G.obj y) hid
    let ψ' : (F.obj b').Hom y ((F.map u).down.obj x) := (F.obj b').reidx hdom rfl ψ
    have hψ'_heq : HEq ψ' ψ := reidx_heq hdom rfl ψ
    -- From comp ⟨B.id b', ψ⟩ ⟨u, φ⟩ = γ, we get ψ' ∘ φ = id!
    have hleft : (F.obj b').comp ψ' φ = (F.obj b').id ((F.map u).down.obj x) := by
      have h2 : HEq ((Grothendieck F).comp (⟨B.id b', ψ⟩ : (Grothendieck F).Hom ⟨b', y⟩ r) ⟨u, φ⟩).2 γ.2 := by
        rw [hhα]
      have hmap_id : HEq ((F.map (B.id b')).down.map φ) φ := by
        generalize hM : (F.map (B.id b')).down = M
        rw [hM] at hid; cases hid; rfl
      have hre : HEq ((F.obj b').reidx (congrArg (fun G => G.down.obj x) (F.map_comp (B.id b') u)).symm rfl
          ((F.map (B.id b')).down.map φ)) φ :=
        HEq.trans (reidx_heq _ rfl _) hmap_id
      have hcomp := comp_heq (congrArg (fun G => G.down.obj x) (congrArg F.map (B.id_comp u))) hdom rfl
        (HEq.symm hψ'_heq) hre
      exact eq_of_heq (HEq.trans (HEq.symm hcomp) h2)
    -- For right inverse: compare ⟨B.id b', reidx (φ ∘ ψ')⟩ with id ⟨b', y⟩ via uniqueness!
    have hright : (F.obj b').comp φ ψ' = (F.obj b').id y := by
      let h1 : (Grothendieck F).Hom ⟨b', y⟩ ⟨b', y⟩ :=
        ⟨B.id b', (F.obj b').reidx hdom.symm rfl ((F.obj b').comp φ ψ')⟩
      let h2 : (Grothendieck F).Hom ⟨b', y⟩ ⟨b', y⟩ := (Grothendieck F).id ⟨b', y⟩
      have h1_comp : (Grothendieck F).comp h1 ⟨u, φ⟩ = ⟨u, φ⟩ := by
        refine sigma_heq (B.id_comp u) ?_
        have hmap_id : HEq ((F.map (B.id b')).down.map φ) φ := by
          generalize hM : (F.map (B.id b')).down = M
          rw [hM] at hid; cases hid; rfl
        have hre1 := reidx_heq hdom.symm rfl ((F.obj b').comp φ ψ')
        have hre2 := HEq.trans (reidx_heq (congrArg (fun G => G.down.obj x) (F.map_comp (B.id b') u)).symm rfl _) hmap_id
        have hc := comp_heq (congrArg (fun G => G.down.obj x) (congrArg F.map (B.id_comp u))) hdom rfl hre1 hre2
        refine HEq.trans hc (heq_of_eq ?_)
        rw [(F.obj b').assoc, hleft, (F.obj b').comp_id]
      have h2_comp : (Grothendieck F).comp h2 ⟨u, φ⟩ = ⟨u, φ⟩ := (Grothendieck F).id_comp ⟨u, φ⟩
      have heq : h1 = h2 := (hcc ⟨b', y⟩ ⟨u, φ⟩ (B.id b') hv).2 h1 h2 h1_comp rfl h2_comp rfl
      have h2' : HEq h1.2 h2.2 := by rw [heq]
      have hL := reidx_heq hdom.symm rfl ((F.obj b').comp φ ψ')
      have hR := reidx_heq (congrArg (fun G => G.down.obj y) (F.map_id b')).symm rfl ((F.obj b').id y)
      exact eq_of_heq (HEq.trans (HEq.symm hL) (HEq.trans h2' hR))
    exact ⟨ψ', hleft, hright⟩
  · rintro ⟨ψ, hleft, hright⟩
    intro r γ v hv
    cases r with | mk b'' z =>
    cases γ with | mk w χ =>
    dsimp only [Grothendieck.proj] at v hv
    have hcomp_obj : (F.map v).down.obj ((F.map u).down.obj x) = (F.map w).down.obj x := by
      have h1 : (F.map (B.comp v u)).down.obj x = (F.map v).down.obj ((F.map u).down.obj x) :=
        congrArg (fun G => G.down.obj x) (F.map_comp v u)
      have h2 : (F.map (B.comp v u)).down.obj x = (F.map w).down.obj x :=
        congrArg (fun G => G.down.obj x) (congrArg F.map hv)
      exact h1.symm.trans h2
    let θ : (F.obj b'').Hom ((F.map v).down.obj y) z :=
      (F.obj b'').comp χ ((F.obj b'').reidx rfl hcomp_obj ((F.map v).down.map ψ))
    refine ⟨⟨⟨v, θ⟩, ?_, rfl⟩, ?_⟩
    · refine sigma_heq hv ?_
      have hre1 := reidx_heq (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl ((F.map v).down.map φ)
      have hre2 := reidx_heq rfl hcomp_obj ((F.map v).down.map ψ)
      have hc := comp_heq (congrArg (fun G => G.down.obj x) (F.map_comp v u)) rfl rfl (HEq.refl θ) hre1
      refine HEq.trans hc ?_
      have hassoc : (F.obj b'').comp ((F.obj b'').comp χ ((F.obj b'').reidx rfl hcomp_obj ((F.map v).down.map ψ)))
          ((F.map v).down.map φ) =
          (F.obj b'').comp χ ((F.obj b'').comp ((F.obj b'').reidx rfl hcomp_obj ((F.map v).down.map ψ)) ((F.map v).down.map φ)) :=
        (F.obj b'').assoc _ _ _
      have hinner : HEq ((F.obj b'').comp ((F.obj b'').reidx rfl hcomp_obj ((F.map v).down.map ψ)) ((F.map v).down.map φ))
          ((F.obj b'').id ((F.map w).down.obj x)) := by
        have h1 := comp_heq rfl rfl hcomp_obj.symm hre2 (HEq.refl ((F.map v).down.map φ))
        refine HEq.trans h1 ?_
        rw [← (F.map v).down.map_comp, hleft, (F.map v).down.map_id]
        have hid_heq : ∀ {a c : (F.obj b'').Obj}, a = c → HEq ((F.obj b'').id a) ((F.obj b'').id c) :=
          fun h => by subst h; rfl
        exact hid_heq hcomp_obj
      have hfin := comp_heq hcomp_obj rfl rfl (HEq.refl χ) hinner
      refine HEq.trans (heq_of_eq hassoc) (HEq.trans hfin (heq_of_eq ((F.obj b'').comp_id χ)))
    · intro h₁ h₂ hh₁ hp₁ hh₂ hp₂
      cases h₁ with | mk v₁ θ₁ =>
      cases h₂ with | mk v₂ θ₂ =>
      dsimp only [Grothendieck.proj] at hp₁ hp₂
      cases hp₁; cases hp₂
      apply congrArg (Sigma.mk v)
      have huniq : ∀ (θ' : (F.obj b'').Hom ((F.map v).down.obj y) z),
          (Grothendieck F).comp (⟨v, θ'⟩ : (Grothendieck F).Hom ⟨b', y⟩ ⟨b'', z⟩) ⟨u, φ⟩ = ⟨w, χ⟩ →
          θ' = θ := by
        intro θ' hh'
        have h2 : HEq ((Grothendieck F).comp (⟨v, θ'⟩ : (Grothendieck F).Hom ⟨b', y⟩ ⟨b'', z⟩) ⟨u, φ⟩).2 χ := by
          rw [hh']
        have hre1 := reidx_heq (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl ((F.map v).down.map φ)
        have hθ'φ : HEq ((F.obj b'').comp θ' ((F.map v).down.map φ)) χ :=
          HEq.trans (HEq.symm (comp_heq (congrArg (fun G => G.down.obj x) (F.map_comp v u)) rfl rfl (HEq.refl θ') hre1)) h2
        have hre2 := reidx_heq rfl hcomp_obj ((F.map v).down.map ψ)
        have hmul := comp_heq rfl hcomp_obj rfl hθ'φ (HEq.symm hre2)
        -- (θ' ∘ F(v)(φ)) ∘ F(v)(ψ) = θ' ∘ F(v)(φ ∘ ψ) = θ' ∘ id = θ'
        have hL : (F.obj b'').comp ((F.obj b'').comp θ' ((F.map v).down.map φ)) ((F.map v).down.map ψ) = θ' := by
          rw [(F.obj b'').assoc, ← (F.map v).down.map_comp, hright, (F.map v).down.map_id, (F.obj b'').comp_id]
        exact eq_of_heq (HEq.trans (heq_of_eq hL.symm) hmul)
      exact (huniq θ₁ hh₁).trans (huniq θ₂ hh₂).symm

private lemma grothendieck_isCoCartesianFibration {B : SmallCat.{u₁}}
    (F : CatFunctor B (CatCat.{u})) :
    IsCoCartesianFibration (Grothendieck.proj F) := by
  intro p b' u
  refine ⟨⟨b', (F.map u).down.obj p.2⟩, rfl, ⟨u, (F.obj b').id _⟩, rfl, ?_⟩
  exact (grothendieck_isCoCartesian_iff F _).mpr (isIso_id (F.obj b') _)

private lemma prodCat_fst_isCoCartesian_iff (A : SmallCat.{u₁}) (K : SmallCat.{u₂})
    {p q : (ProdCat A K).Obj} (f : (ProdCat A K).Hom p q) :
    IsCoCartesian (ProdCat.fst A K) f ↔ K.IsIso f.2 := by
  cases p with | mk a k =>
  cases q with | mk a' k' =>
  cases f with | mk u w =>
  dsimp only
  constructor
  · intro hcc
    rcases (hcc (a', k) (u, K.id k) (A.id a') (A.id_comp u)).1 with ⟨h, hhf, hph⟩
    cases h with | mk v w' =>
    dsimp only [ProdCat.fst] at hph
    subst hph
    have hleft : K.comp w' w = K.id k := congrArg Prod.snd hhf
    have hright : K.comp w w' = K.id k' := by
      have h1 : (ProdCat A K).comp (A.id a', K.comp w w') (u, w) = (u, w) :=
        Prod.ext (A.id_comp u) (by dsimp only [ProdCat]; rw [K.assoc, hleft, K.comp_id])
      have h2 : (ProdCat A K).comp (A.id a', K.id k') (u, w) = (u, w) :=
        Prod.ext (A.id_comp u) (K.id_comp w)
      have heq := (hcc (a', k') (u, w) (A.id a') (A.id_comp u)).2 _ _ h1 rfl h2 rfl
      exact congrArg Prod.snd heq
    exact ⟨w', hleft, hright⟩
  · rintro ⟨w', hleft, hright⟩
    intro z g v hv
    cases z with | mk a'' k'' =>
    cases g with | mk u' w'' =>
    refine ⟨⟨(v, K.comp w'' w'), ?_, rfl⟩, ?_⟩
    · exact Prod.ext hv (by dsimp only [ProdCat]; rw [K.assoc, hleft, K.comp_id])
    · intro h₁ h₂ hh₁ hp₁ hh₂ hp₂
      cases h₁ with | mk v₁ w₁ =>
      cases h₂ with | mk v₂ w₂ =>
      dsimp only [ProdCat.fst] at hp₁ hp₂
      subst hp₁; subst hp₂
      congr 1
      have h1 : K.comp w₁ w = w'' := congrArg Prod.snd hh₁
      have h2 : K.comp w₂ w = w'' := congrArg Prod.snd hh₂
      have hw : w₁ = K.comp w'' w' := by
        rw [← h1, K.assoc, hright, K.comp_id]
      have hw2 : w₂ = K.comp w'' w' := by
        rw [← h2, K.assoc, hright, K.comp_id]
      exact hw.trans hw2.symm

private lemma prodCat_fst_isCoCartesianFibration (A : SmallCat.{u₁}) (K : SmallCat.{u₂}) :
    IsCoCartesianFibration (ProdCat.fst A K) := by
  intro p a' u
  refine ⟨(a', p.2), rfl, (u, K.id p.2), rfl, ?_⟩
  exact (prodCat_fst_isCoCartesian_iff A K (p := p) (q := (a', p.2)) (u, K.id p.2)).mpr (isIso_id K p.2)

-- ============================================================================
-- Section 2: Generic CoCartIso Builder & FiberCat Helpers
-- ============================================================================

private lemma iso_preserves_cocart {E₁ : SmallCat.{u₁}} {E₂ : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    {p₁ : CatFunctor E₁ B} {p₂ : CatFunctor E₂ B}
    (toFun : CatFunctor E₁ E₂) (invFun : CatFunctor E₂ E₁)
    (left_inv : CatFunctor.comp invFun toFun = CatFunctor.id E₁)
    (right_inv : CatFunctor.comp toFun invFun = CatFunctor.id E₂)
    (comm_to : CatFunctor.comp p₂ toFun = p₁)
    (comm_inv : CatFunctor.comp p₁ invFun = p₂)
    {x y : E₁.Obj} (f : E₁.Hom x y) (hf : IsCoCartesian p₁ f) :
    IsCoCartesian p₂ (toFun.map f) := by
  have hobj_lr : ∀ z : E₂.Obj, toFun.obj (invFun.obj z) = z := fun z =>
    congrArg (fun G => G.obj z) right_inv
  have hobj_rl : ∀ x : E₁.Obj, invFun.obj (toFun.obj x) = x := fun x =>
    congrArg (fun G => G.obj x) left_inv
  have hp2_to : ∀ x : E₁.Obj, p₂.obj (toFun.obj x) = p₁.obj x := fun x =>
    congrArg (fun G => G.obj x) comm_to
  have hp1_inv : ∀ z : E₂.Obj, p₁.obj (invFun.obj z) = p₂.obj z := fun z =>
    congrArg (fun G => G.obj z) comm_inv
  have hmap_rl : ∀ {a b : E₁.Obj} (m : E₁.Hom a b),
      HEq (invFun.map (toFun.map m)) m := by
    intro a b m
    change HEq ((CatFunctor.comp invFun toFun).map m) ((CatFunctor.id E₁).map m)
    generalize hM : CatFunctor.comp invFun toFun = M
    rw [hM] at left_inv; cases left_inv; rfl
  have hmap_lr : ∀ {a b : E₂.Obj} (m : E₂.Hom a b),
      HEq (toFun.map (invFun.map m)) m := by
    intro a b m
    change HEq ((CatFunctor.comp toFun invFun).map m) ((CatFunctor.id E₂).map m)
    generalize hM : CatFunctor.comp toFun invFun = M
    rw [hM] at right_inv; cases right_inv; rfl
  have hp2_map : ∀ {a b : E₁.Obj} (m : E₁.Hom a b),
      HEq (p₂.map (toFun.map m)) (p₁.map m) := by
    intro a b m
    change HEq ((CatFunctor.comp p₂ toFun).map m) (p₁.map m)
    generalize hM : CatFunctor.comp p₂ toFun = M
    rw [hM] at comm_to; cases comm_to; rfl
  have hp1_map : ∀ {a b : E₂.Obj} (m : E₂.Hom a b),
      HEq (p₁.map (invFun.map m)) (p₂.map m) := by
    intro a b m
    change HEq ((CatFunctor.comp p₁ invFun).map m) (p₂.map m)
    generalize hM : CatFunctor.comp p₁ invFun = M
    rw [hM] at comm_inv; cases comm_inv; rfl
  intro z g v hv
  let g' : E₁.Hom x (invFun.obj z) := E₁.reidx (hobj_rl x) rfl (invFun.map g)
  let v' : B.Hom (p₁.obj y) (p₁.obj (invFun.obj z)) := B.reidx (hp2_to y) (hp1_inv z).symm v
  have hv' : B.comp v' (p₁.map f) = p₁.map g' := by
    apply eq_of_heq
    have hL := comp_heq (hp2_to x).symm (hp2_to y).symm (hp1_inv z)
      (reidx_heq (hp2_to y) (hp1_inv z).symm v) (HEq.symm (hp2_map f))
    have hR := HEq.trans (map_heq p₁ (hobj_rl x).symm rfl (reidx_heq (hobj_rl x) rfl (invFun.map g)))
      (hp1_map g)
    exact HEq.trans hL (HEq.trans (heq_of_eq hv) (HEq.symm hR))
  rcases (hf (invFun.obj z) g' v' hv').1 with ⟨h', hh'f, hph'⟩
  let h : E₂.Hom (toFun.obj y) z := E₂.reidx rfl (hobj_lr z) (toFun.map h')
  refine ⟨⟨h, ?_, ?_⟩, ?_⟩
  · apply eq_of_heq
    have hc := comp_heq rfl rfl (hobj_lr z).symm (reidx_heq rfl (hobj_lr z) (toFun.map h')) (HEq.refl (toFun.map f))
    have hm := HEq.trans hc (heq_of_eq (toFun.map_comp h' f).symm)
    have h1 := HEq.trans hm (heq_of_eq (congrArg toFun.map hh'f))
    have h2 := map_heq toFun (hobj_rl x).symm rfl (reidx_heq (hobj_rl x) rfl (invFun.map g))
    exact HEq.trans h1 (HEq.trans h2 (hmap_lr g))
  · apply eq_of_heq
    have h1 := map_heq p₂ rfl (hobj_lr z).symm (reidx_heq rfl (hobj_lr z) (toFun.map h'))
    have h2 := HEq.trans h1 (hp2_map h')
    have h3 := HEq.trans h2 (heq_of_eq hph')
    exact HEq.trans h3 (reidx_heq (hp2_to y) (hp1_inv z).symm v)
  · intro h₁ h₂ hh₁ hp₁ hh₂ hp₂
    let k₁ : E₁.Hom y (invFun.obj z) := E₁.reidx (hobj_rl y) rfl (invFun.map h₁)
    let k₂ : E₁.Hom y (invFun.obj z) := E₁.reidx (hobj_rl y) rfl (invFun.map h₂)
    have hk_comp : ∀ (k : E₂.Hom (toFun.obj y) z), E₂.comp k (toFun.map f) = g →
        E₁.comp (E₁.reidx (hobj_rl y) rfl (invFun.map k)) f = g' := by
      intro k hk
      apply eq_of_heq
      have h1 := comp_heq (hobj_rl x).symm (hobj_rl y).symm rfl
        (reidx_heq (hobj_rl y) rfl (invFun.map k)) (HEq.symm (hmap_rl f))
      have h2 := HEq.trans h1 (heq_of_eq (invFun.map_comp k (toFun.map f)).symm)
      have h3 := HEq.trans h2 (heq_of_eq (congrArg invFun.map hk))
      exact HEq.trans h3 (HEq.symm (reidx_heq (hobj_rl x) rfl (invFun.map g)))
    have hk_proj : ∀ (k : E₂.Hom (toFun.obj y) z), p₂.map k = v →
        p₁.map (E₁.reidx (hobj_rl y) rfl (invFun.map k)) = v' := by
      intro k hk
      apply eq_of_heq
      have h1 := map_heq p₁ (hobj_rl y).symm rfl (reidx_heq (hobj_rl y) rfl (invFun.map k))
      have h2 := HEq.trans h1 (hp1_map k)
      have h3 := HEq.trans h2 (heq_of_eq hk)
      exact HEq.trans h3 (HEq.symm (reidx_heq (hp2_to y) (hp1_inv z).symm v))
    have hk_eq : k₁ = k₂ :=
      (hf (invFun.obj z) g' v' hv').2 k₁ k₂ (hk_comp h₁ hh₁) (hk_proj h₁ hp₁) (hk_comp h₂ hh₂) (hk_proj h₂ hp₂)
    have hinv_eq : HEq (invFun.map h₁) (invFun.map h₂) :=
      HEq.trans (HEq.symm (reidx_heq (hobj_rl y) rfl (invFun.map h₁)))
        (HEq.trans (heq_of_eq hk_eq) (reidx_heq (hobj_rl y) rfl (invFun.map h₂)))
    exact eq_of_heq (HEq.trans (HEq.symm (hmap_lr h₁))
      (HEq.trans (map_heq toFun rfl rfl hinv_eq) (hmap_lr h₂)))

private def mkCoCartIso {E₁ : SmallCat.{u₁}} {E₂ : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    {p₁ : CatFunctor E₁ B} {p₂ : CatFunctor E₂ B}
    (toFun : CatFunctor E₁ E₂) (invFun : CatFunctor E₂ E₁)
    (left_inv : CatFunctor.comp invFun toFun = CatFunctor.id E₁)
    (right_inv : CatFunctor.comp toFun invFun = CatFunctor.id E₂)
    (comm_to : CatFunctor.comp p₂ toFun = p₁)
    (comm_inv : CatFunctor.comp p₁ invFun = p₂) : CoCartIso p₁ p₂ where
  toFun := toFun
  invFun := invFun
  left_inv := left_inv
  right_inv := right_inv
  comm_to := comm_to
  comm_inv := comm_inv
  preserves_cocart := fun f hf =>
    iso_preserves_cocart toFun invFun left_inv right_inv comm_to comm_inv f hf
  reflects_cocart := fun {x y} f hf => by
    have h := iso_preserves_cocart invFun toFun right_inv left_inv comm_inv comm_to (toFun.map f) hf
    have hobj : ∀ a : E₁.Obj, invFun.obj (toFun.obj a) = a := fun a =>
      congrArg (fun G => G.obj a) left_inv
    have hmap : ∀ {a b : E₁.Obj} (m : E₁.Hom a b), HEq (invFun.map (toFun.map m)) m := by
      intro a b m
      change HEq ((CatFunctor.comp invFun toFun).map m) ((CatFunctor.id E₁).map m)
      generalize hM : CatFunctor.comp invFun toFun = M
      rw [hM] at left_inv; cases left_inv; rfl
    have hstep : ∀ {a b : E₁.Obj} (ha : a = x) (hb : b = y) (m : E₁.Hom a b),
        HEq m f → IsCoCartesian p₁ m → IsCoCartesian p₁ f := by
      intro a b ha hb m hm hcc
      cases ha; cases hb; cases eq_of_heq hm; exact hcc
    exact hstep (hobj x) (hobj y) (invFun.map (toFun.map f)) (hmap f) h

-- ============================================================================
-- Section 3: Part (1) — General Iterated Unstraightening (Fubini) Theorem
-- ============================================================================

private lemma slice_pair_eq {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u}))
    {a a' : A.Obj} {k k' : K.Obj} (f : A.Hom a a') (u : K.Hom k k') :
    ((E.map (X := (a', k)) (Y := (a', k')) (A.id a', u)).down.comp
      (E.map (X := (a, k)) (Y := (a', k)) (f, K.id k)).down) =
    (E.map (X := (a, k)) (Y := (a', k')) (f, u)).down := by
  have h1 : (ProdCat A K).comp (X := (a, k)) (Y := (a', k)) (Z := (a', k'))
      (A.id a', u) (f, K.id k) = (f, u) :=
    Prod.ext (A.id_comp f) (K.comp_id u)
  have h2 := congrArg ULift.down (E.map_comp (X := (a, k)) (Y := (a', k)) (Z := (a', k'))
    (A.id a', u) (f, K.id k))
  rw [h1] at h2
  exact h2.symm

private def fubiniToFun {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    CatFunctor (Grothendieck (CurriedGrothendieck E)) (Grothendieck E) where
  obj p := ⟨(p.1, p.2.1), p.2.2⟩
  map {p q} α :=
    ⟨(α.1, α.2.1),
      (E.obj (q.1, q.2.1)).reidx
        (congrArg (fun G => G.obj p.2.2) (slice_pair_eq E α.1 α.2.1)) rfl
        α.2.2⟩
  map_id p := by
    cases p with | mk a kx =>
    cases kx with | mk k x =>
    refine sigma_heq (Prod.ext rfl ((iteratedProjK E).map_id ⟨a, ⟨k, x⟩⟩)) ?_
    have hL1 := reidx_heq
      (congrArg (fun G => G.obj x) (slice_pair_eq E (A.id a) (iteratedProjK E |>.map ((Grothendieck (CurriedGrothendieck E)).id ⟨a, ⟨k, x⟩⟩))))
      rfl ((Grothendieck (CurriedGrothendieck E)).id ⟨a, ⟨k, x⟩⟩).2.2
    have hmid : HEq ((Grothendieck (CurriedGrothendieck E)).id ⟨a, ⟨k, x⟩⟩).2
        ((Grothendieck (sliceFunctor E a)).id ⟨k, x⟩) :=
      reidx_heq (congrArg (fun G => G.down.obj ⟨k, x⟩) ((CurriedGrothendieck E).map_id a)).symm rfl _
    have hmid2 : HEq ((Grothendieck (CurriedGrothendieck E)).id ⟨a, ⟨k, x⟩⟩).2.2
        ((Grothendieck (sliceFunctor E a)).id ⟨k, x⟩).2 := by
      have hstep : ∀ {p₁ : (Grothendieck (sliceFunctor E a)).Obj} (hp : p₁ = ⟨k, x⟩)
          (m₁ : (Grothendieck (sliceFunctor E a)).Hom p₁ ⟨k, x⟩)
          (m₂ : (Grothendieck (sliceFunctor E a)).Hom ⟨k, x⟩ ⟨k, x⟩),
          HEq m₁ m₂ → HEq m₁.2 m₂.2 := by
        intro p₁ hp m₁ m₂ hm; cases hp; cases eq_of_heq hm; rfl
      exact hstep (congrArg (fun G => G.down.obj ⟨k, x⟩) ((CurriedGrothendieck E).map_id a)) _ _ hmid
    have hR1 := reidx_heq (congrArg (fun G => G.down.obj x) ((sliceFunctor E a).map_id k)).symm rfl ((E.obj (a, k)).id x)
    have hR2 := reidx_heq (congrArg (fun G => G.down.obj x) (E.map_id (a, k))).symm rfl ((E.obj (a, k)).id x)
    exact HEq.trans hL1 (HEq.trans hmid2 (HEq.trans hR1 (HEq.symm hR2)))
  map_comp {p q r} β α := by
    cases p with | mk a₀ kx₀ => cases kx₀ with | mk k₀ x₀ =>
    cases q with | mk a₁ kx₁ => cases kx₁ with | mk k₁ x₁ =>
    cases r with | mk a₂ kx₂ => cases kx₂ with | mk k₂ x₂ =>
    cases β with | mk g β2 => cases β2 with | mk v ψ =>
    cases α with | mk f α2 => cases α2 with | mk u φ =>
    refine sigma_heq (Prod.ext rfl (by
      have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck (sliceFunctor E a₂)).Obj}
          (hx : x₁ = x₂) (hy : y₁ = y₂) (m : (Grothendieck (sliceFunctor E a₂)).Hom x₁ y₁),
          HEq ((Grothendieck (sliceFunctor E a₂)).reidx hx hy m).1 m.1 :=
        fun hx hy _ => by cases hx; cases hy; rfl
      exact congrArg (K.comp v) (eq_of_heq (hfst
        (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((CurriedGrothendieck E).map_comp g f)).symm rfl
        (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩))))) ?_
    -- Both sides are HEq to (E.obj (a₂, k₂)).comp ψ ((E.map (g, v)).down.map φ)!
    have hL1 := reidx_heq
      (congrArg (fun G => G.obj x₀) (slice_pair_eq E (A.comp g f)
        (((Grothendieck (CurriedGrothendieck E)).comp ⟨g, ⟨v, ψ⟩⟩ ⟨f, ⟨u, φ⟩⟩).2.1))) rfl
      (((Grothendieck (CurriedGrothendieck E)).comp ⟨g, ⟨v, ψ⟩⟩ ⟨f, ⟨u, φ⟩⟩).2.2)
    have hstep_snd : ∀ {p₁ p₂ : (Grothendieck (sliceFunctor E a₂)).Obj}
        (hp : p₁ = p₂)
        (m₁ : (Grothendieck (sliceFunctor E a₂)).Hom p₁ ⟨k₁, (E.map (g, K.id k₁)).down.obj x₁⟩)
        (m₂ : (Grothendieck (sliceFunctor E a₂)).Hom p₂ ⟨k₁, (E.map (g, K.id k₁)).down.obj x₁⟩),
        HEq m₁ m₂ → HEq m₁.2 m₂.2 := by
      intro p₁ p₂ hp m₁ m₂ hm; cases hp; cases eq_of_heq hm; rfl
    have hmid_re := reidx_heq
      (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((CurriedGrothendieck E).map_comp g f)).symm rfl
      (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)
    have hmid_snd := hstep_snd (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((CurriedGrothendieck E).map_comp g f))
      _ _ hmid_re
    have hmid_map := reidx_heq
      (congrArg (fun H => H.down.obj ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀)) ((sliceNatTrans E g).naturality u)) rfl
      ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.map φ)
    have hinnerL : HEq (((Grothendieck (sliceFunctor E a₂)).reidx
        (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((CurriedGrothendieck E).map_comp g f)).symm rfl
        (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)).2)
        ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.map φ) :=
      HEq.trans hmid_snd hmid_map
    let m := (Grothendieck (sliceFunctor E a₂)).reidx
      (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((CurriedGrothendieck E).map_comp g f)).symm rfl
      (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)
    have hL2 := reidx_heq
      (congrArg (fun G => G.down.obj ((E.map (X := (a₀, k₀)) (Y := (a₂, k₀)) (A.comp g f, K.id k₀)).down.obj x₀))
        ((sliceFunctor E a₂).map_comp v m.1)).symm rfl
      ((E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down.map m.2)
    have hL3 := map_heq (E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down
      (by
        have h2 := congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((CurriedGrothendieck E).map_comp g f)
        have h3 := congrArg (fun H => H.down.obj ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀))
          ((sliceNatTrans E g).naturality u)
        have hobj_eq : ∀ {p₁ p₂ : (Grothendieck (sliceFunctor E a₂)).Obj} (hp : p₁ = p₂)
            {m₁ : (Grothendieck (sliceFunctor E a₂)).Hom p₁ ⟨k₁, (E.map (g, K.id k₁)).down.obj x₁⟩}
            {m₂ : (Grothendieck (sliceFunctor E a₂)).Hom p₂ ⟨k₁, (E.map (g, K.id k₁)).down.obj x₁⟩},
            HEq m₁ m₂ → ((sliceFunctor E a₂).map m₁.1).down.obj p₁.2 = ((sliceFunctor E a₂).map m₂.1).down.obj p₂.2 := by
          intro p₁ p₂ hp m₁ m₂ hm; cases hp; cases eq_of_heq hm; rfl
        exact (hobj_eq h2 hmid_re).trans h3.symm)
      rfl hinnerL
    have hpair_map : HEq ((E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down.map
        ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.map φ))
        ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.map φ) := by
      have hsp := slice_pair_eq E g v
      have h : ∀ (M : CatFunctor (E.obj (a₁, k₁)) (E.obj (a₂, k₂))),
          M = (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down →
          HEq (M.map φ) ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.map φ) := by
        intro M hM; subst hM; rfl
      exact h _ hsp
    have hL_all : HEq (((Grothendieck (CurriedGrothendieck E)).comp ⟨g, ⟨v, ψ⟩⟩ ⟨f, ⟨u, φ⟩⟩).2.2)
        ((E.obj (a₂, k₂)).comp ψ
          ((E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down.map
            ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.map φ))) := by
      have hdomL : ((sliceFunctor E a₂).map (K.comp v m.1)).down.obj ((E.map (X := (a₀, k₀)) (Y := (a₂, k₀)) (A.comp g f, K.id k₀)).down.obj x₀) =
          (E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down.obj
            ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.obj
              ((E.map (X := (a₁, k₀)) (Y := (a₁, k₁)) (A.id a₁, u)).down.obj
                ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀))) := by
        have h1 := congrArg (fun G => G.obj x₀) (slice_pair_eq E (A.comp g f) (K.comp v m.1))
        have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck (sliceFunctor E a₂)).Obj}
            (hx : x₁ = x₂) (hy : y₁ = y₂) (m : (Grothendieck (sliceFunctor E a₂)).Hom x₁ y₁),
            HEq ((Grothendieck (sliceFunctor E a₂)).reidx hx hy m).1 m.1 :=
          fun hx hy _ => by cases hx; cases hy; rfl
        have hk : K.comp v m.1 = K.comp v u :=
          congrArg (K.comp v) (eq_of_heq (hfst
            (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((CurriedGrothendieck E).map_comp g f)).symm rfl
            (((CurriedGrothendieck E).map g).down.map ⟨u, φ⟩)))
        have h2 := congrArg (fun G => G.down.obj x₀) (E.map_comp (X := (a₀, k₀)) (Y := (a₁, k₁)) (Z := (a₂, k₂)) (g, v) (f, u))
        have h3 := congrArg (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj (congrArg (fun G => G.obj x₀) (slice_pair_eq E f u))
        have h4 := congrArg (fun G => G.obj ((E.map (X := (a₁, k₀)) (Y := (a₁, k₁)) (A.id a₁, u)).down.obj
          ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀))) (slice_pair_eq E g v)
        exact h1.trans (by rw [hk]; exact h2.trans (h3.symm.trans h4.symm))
      exact comp_heq hdomL rfl rfl (HEq.refl ψ) (HEq.trans hL2 hL3)
    -- Now RHS:
    let φ' : (E.obj (a₁, k₁)).Hom ((E.map (X := (a₀, k₀)) (Y := (a₁, k₁)) (f, u)).down.obj x₀) x₁ :=
      (E.obj (a₁, k₁)).reidx (congrArg (fun G : CatFunctor (E.obj (a₀, k₀)) (E.obj (a₁, k₁)) => G.obj x₀) (slice_pair_eq E f u)) rfl φ
    let ψ' : (E.obj (a₂, k₂)).Hom ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj x₁) x₂ :=
      (E.obj (a₂, k₂)).reidx (congrArg (fun G : CatFunctor (E.obj (a₁, k₁)) (E.obj (a₂, k₂)) => G.obj x₁) (slice_pair_eq E g v)) rfl ψ
    have hR1 : HEq ψ' ψ := reidx_heq _ rfl ψ
    have hR2 := reidx_heq (congrArg (fun G => G.down.obj x₀) (E.map_comp (X := (a₀, k₀)) (Y := (a₁, k₁)) (Z := (a₂, k₂)) (g, v) (f, u))).symm rfl
      ((E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.map φ')
    have hR3 := map_heq (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down
      (congrArg (fun G : CatFunctor (E.obj (a₀, k₀)) (E.obj (a₁, k₁)) => G.obj x₀) (slice_pair_eq E f u)).symm rfl
      (reidx_heq (congrArg (fun G : CatFunctor (E.obj (a₀, k₀)) (E.obj (a₁, k₁)) => G.obj x₀) (slice_pair_eq E f u)) rfl φ)
    have hR_all : HEq (((Grothendieck E).comp (⟨(g, v), ψ'⟩ : (Grothendieck E).Hom ⟨(a₁, k₁), x₁⟩ ⟨(a₂, k₂), x₂⟩)
        (⟨(f, u), φ'⟩ : (Grothendieck E).Hom ⟨(a₀, k₀), x₀⟩ ⟨(a₁, k₁), x₁⟩)).2)
        ((E.obj (a₂, k₂)).comp ψ
          ((E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down.map
            ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.map φ))) := by
      have hdomR : (E.map (X := (a₀, k₀)) (Y := (a₂, k₂)) (A.comp g f, K.comp v u)).down.obj x₀ =
          (E.map (X := (a₂, k₁)) (Y := (a₂, k₂)) (A.id a₂, v)).down.obj
            ((E.map (X := (a₁, k₁)) (Y := (a₂, k₁)) (g, K.id k₁)).down.obj
              ((E.map (X := (a₁, k₀)) (Y := (a₁, k₁)) (A.id a₁, u)).down.obj
                ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀))) := by
        have h2 := congrArg (fun G => G.down.obj x₀) (E.map_comp (X := (a₀, k₀)) (Y := (a₁, k₁)) (Z := (a₂, k₂)) (g, v) (f, u))
        have h3 := congrArg (E.map (X := (a₁, k₁)) (Y := (a₂, k₂)) (g, v)).down.obj (congrArg (fun G => G.obj x₀) (slice_pair_eq E f u))
        have h4 := congrArg (fun G => G.obj ((E.map (X := (a₁, k₀)) (Y := (a₁, k₁)) (A.id a₁, u)).down.obj
          ((E.map (X := (a₀, k₀)) (Y := (a₁, k₀)) (f, K.id k₀)).down.obj x₀))) (slice_pair_eq E g v)
        exact h2.trans (h3.symm.trans h4.symm)
      exact comp_heq hdomR (congrArg (fun G => G.obj x₁) (slice_pair_eq E g v)).symm rfl
        hR1 (HEq.trans hR2 (HEq.trans hR3 (HEq.symm hpair_map)))
    exact HEq.trans hL1 (HEq.trans hL_all (HEq.symm hR_all))

private def fubiniInvFun {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    CatFunctor (Grothendieck E) (Grothendieck (CurriedGrothendieck E)) where
  obj p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  map {p q} β :=
    ⟨β.1.1, ⟨β.1.2,
      (E.obj q.1).reidx
        (congrArg (fun G => G.obj p.2) (slice_pair_eq E β.1.1 β.1.2)).symm rfl
        β.2⟩⟩
  map_id p := by
    cases p with | mk ak x => cases ak with | mk a k =>
    apply congrArg (Sigma.mk (A.id a))
    refine sigma_heq (by
      have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck (sliceFunctor E a)).Obj}
          (hx : x₁ = x₂) (hy : y₁ = y₂) (m : (Grothendieck (sliceFunctor E a)).Hom x₁ y₁),
          HEq ((Grothendieck (sliceFunctor E a)).reidx hx hy m).1 m.1 :=
        fun hx hy _ => by cases hx; cases hy; rfl
      exact (eq_of_heq (hfst
        (congrArg (fun G => G.down.obj ⟨k, x⟩) ((CurriedGrothendieck E).map_id a)).symm rfl
        ((Grothendieck (sliceFunctor E a)).id ⟨k, x⟩))).symm) ?_
    have hL1 := reidx_heq (congrArg (fun G => G.obj x) (slice_pair_eq E (A.id a) (K.id k))).symm rfl
      ((E.obj (a, k)).reidx (congrArg (fun G => G.down.obj x) (E.map_id (a, k))).symm rfl ((E.obj (a, k)).id x))
    have hL2 := reidx_heq (congrArg (fun G => G.down.obj x) (E.map_id (a, k))).symm rfl ((E.obj (a, k)).id x)
    have hmid := reidx_heq (congrArg (fun G => G.down.obj ⟨k, x⟩) ((CurriedGrothendieck E).map_id a)).symm rfl
      ((Grothendieck (sliceFunctor E a)).id ⟨k, x⟩)
    have hstep : ∀ {p₁ : (Grothendieck (sliceFunctor E a)).Obj} (hp : p₁ = ⟨k, x⟩)
        (m₁ : (Grothendieck (sliceFunctor E a)).Hom p₁ ⟨k, x⟩)
        (m₂ : (Grothendieck (sliceFunctor E a)).Hom ⟨k, x⟩ ⟨k, x⟩),
        HEq m₁ m₂ → HEq m₁.2 m₂.2 := by
      intro p₁ hp m₁ m₂ hm; cases hp; cases eq_of_heq hm; rfl
    have hR1 := hstep (congrArg (fun G => G.down.obj ⟨k, x⟩) ((CurriedGrothendieck E).map_id a)) _ _ hmid
    have hR2 := reidx_heq (congrArg (fun G => G.down.obj x) ((sliceFunctor E a).map_id k)).symm rfl ((E.obj (a, k)).id x)
    exact HEq.trans hL1 (HEq.trans hL2 (HEq.symm (HEq.trans hR1 hR2)))
  map_comp {p q r} γ β := by
    -- Follows from fubiniToFun being a functor and inverse on objects & morphisms!
    have hobj : ∀ x, (fubiniToFun E).obj ⟨x.1.1, ⟨x.1.2, x.2⟩⟩ = x := fun x => by
      cases x with | mk ak y => cases ak; rfl
    -- Direct check using fubiniToFun.map_comp + injectivity of fubiniToFun.map!
    have hre_inv : ∀ {a b : (Grothendieck E).Obj} (m : (Grothendieck E).Hom a b),
        HEq ((fubiniToFun E).map (⟨m.1.1, ⟨m.1.2, (E.obj b.1).reidx (congrArg (fun G => G.obj a.2) (slice_pair_eq E m.1.1 m.1.2)).symm rfl m.2⟩⟩ :
          (Grothendieck (CurriedGrothendieck E)).Hom ⟨a.1.1, ⟨a.1.2, a.2⟩⟩ ⟨b.1.1, ⟨b.1.2, b.2⟩⟩)) m := by
      intro a b m
      cases a with | mk ak x => cases ak with | mk a k =>
      cases b with | mk ak' y => cases ak' with | mk a' k' =>
      cases m with | mk fu φ => cases fu with | mk f u =>
      apply heq_of_eq
      apply congrArg (Sigma.mk (f, u))
      apply eq_of_heq
      exact HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _)
    have hto_inj : ∀ {x y : (Grothendieck (CurriedGrothendieck E)).Obj}
        (m₁ m₂ : (Grothendieck (CurriedGrothendieck E)).Hom x y),
        (fubiniToFun E).map m₁ = (fubiniToFun E).map m₂ → m₁ = m₂ := by
      intro x y m₁ m₂ h
      cases x with | mk a kx => cases kx with | mk k x =>
      cases y with | mk a' kx' => cases kx' with | mk k' y =>
      cases m₁ with | mk f₁ m₁' => cases m₁' with | mk u₁ φ₁ =>
      cases m₂ with | mk f₂ m₂' => cases m₂' with | mk u₂ φ₂ =>
      have h1 : (f₁, u₁) = (f₂, u₂) := congrArg Sigma.fst h
      have hf : f₁ = f₂ := congrArg Prod.fst h1
      have hu : u₁ = u₂ := congrArg Prod.snd h1
      subst hf; subst hu
      apply congrArg (Sigma.mk f₁)
      apply congrArg (Sigma.mk u₁)
      have h2 : HEq ((fubiniToFun E).map ⟨f₁, ⟨u₁, φ₁⟩⟩).2 ((fubiniToFun E).map ⟨f₁, ⟨u₁, φ₂⟩⟩).2 := by
        rw [h]
      exact eq_of_heq (HEq.trans (HEq.symm (reidx_heq _ rfl φ₁)) (HEq.trans h2 (reidx_heq _ rfl φ₂)))
    apply hto_inj
    rw [(fubiniToFun E).map_comp]
    cases p with | mk ak₀ x₀ => cases ak₀ with | mk a₀ k₀ =>
    cases q with | mk ak₁ x₁ => cases ak₁ with | mk a₁ k₁ =>
    cases r with | mk ak₂ x₂ => cases ak₂ with | mk a₂ k₂ =>
    have h1 := eq_of_heq (hre_inv ((Grothendieck E).comp γ β))
    have h2 := eq_of_heq (hre_inv γ)
    have h3 := eq_of_heq (hre_inv β)
    exact h1.trans (by rw [h2, h3]; rfl)

private def fubiniCoCartIso {A : SmallCat.{u₁}} {K : SmallCat.{u₂}}
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    CoCartIso (Grothendieck.proj (CurriedGrothendieck E))
      (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) :=
  mkCoCartIso (fubiniToFun E) (fubiniInvFun E)
    (functor_ext (by funext p; cases p with | mk a kx => cases kx; rfl) (by
      intro p q α
      cases p with | mk a kx => cases kx with | mk k x =>
      cases q with | mk a' kx' => cases kx' with | mk k' y =>
      cases α with | mk f α' => cases α' with | mk u φ =>
      apply heq_of_eq
      apply congrArg (Sigma.mk f)
      apply congrArg (Sigma.mk u)
      exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))))
    (functor_ext (by funext p; cases p with | mk ak x => cases ak; rfl) (by
      intro p q β
      cases p with | mk ak x => cases ak with | mk a k =>
      cases q with | mk ak' y => cases ak' with | mk a' k' =>
      cases β with | mk fu φ => cases fu with | mk f u =>
      apply heq_of_eq
      apply congrArg (Sigma.mk (f, u))
      exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))))
    (functor_ext rfl (fun _ => HEq.rfl))
    (functor_ext rfl (fun _ => HEq.rfl))

private lemma grothendieck_isIso_iff {B : SmallCat.{u₁}} (F : CatFunctor B (CatCat.{u}))
    {p q : (Grothendieck F).Obj} (α : (Grothendieck F).Hom p q) :
    (Grothendieck F).IsIso α → B.IsIso α.1 ∧ (F.obj q.1).IsIso α.2 := by
  rintro ⟨β, hleft, hright⟩
  cases p with | mk b x =>
  cases q with | mk b' y =>
  cases α with | mk u φ =>
  cases β with | mk v ψ =>
  have hvu : B.comp v u = B.id b := congrArg Sigma.fst hleft
  have huv : B.comp u v = B.id b' := congrArg Sigma.fst hright
  refine ⟨⟨v, hvu, huv⟩, ?_⟩
  -- Inverse of φ is (F.map u).down.map ψ (reindexed along F.map_comp u v and huv)!
  have hobj_uv : (F.map u).down.obj ((F.map v).down.obj y) = y := by
    have h1 := congrArg (fun G => G.down.obj y) (F.map_comp u v)
    have h2 := congrArg (fun G => G.down.obj y) (congrArg F.map huv)
    have h3 := congrArg (fun G => G.down.obj y) (F.map_id b')
    exact h1.symm.trans (h2.trans h3)
  let φ_inv : (F.obj b').Hom y ((F.map u).down.obj x) :=
    (F.obj b').reidx hobj_uv rfl ((F.map u).down.map ψ)
  refine ⟨φ_inv, ?_, ?_⟩
  · -- φ_inv ∘ φ = id: from hleft, ψ ∘ F(v)(φ) = id_x, apply F(u)!
    have hL2 : HEq ((Grothendieck F).comp ⟨v, ψ⟩ ⟨u, φ⟩).2 ((Grothendieck F).id ⟨b, x⟩).2 := by
      rw [hleft]
    have hre1 := reidx_heq (congrArg (fun G => G.down.obj x) (F.map_comp v u)).symm rfl ((F.map v).down.map φ)
    have hre2 := reidx_heq (congrArg (fun G => G.down.obj x) (F.map_id b)).symm rfl ((F.obj b).id x)
    have hobj_vu : (F.map v).down.obj ((F.map u).down.obj x) = x := by
      have h1 := congrArg (fun G => G.down.obj x) (F.map_comp v u)
      have h2 := congrArg (fun G => G.down.obj x) (congrArg F.map hvu)
      have h3 := congrArg (fun G => G.down.obj x) (F.map_id b)
      exact h1.symm.trans (h2.trans h3)
    have hψφ : HEq ((F.obj b).comp ψ ((F.map v).down.map φ)) ((F.obj b).id x) :=
      HEq.trans (HEq.symm (comp_heq (congrArg (fun G => G.down.obj x) (F.map_comp v u)) rfl rfl (HEq.refl ψ) hre1))
        (HEq.trans hL2 hre2)
    have hmap_ψφ := map_heq (F.map u).down hobj_vu rfl hψφ
    have hmap_comp := HEq.trans (heq_of_eq ((F.map u).down.map_comp ψ ((F.map v).down.map φ)).symm) hmap_ψφ
    have hmap_id := HEq.trans hmap_comp (heq_of_eq ((F.map u).down.map_id x))
    have hfu_fv : HEq ((F.map u).down.map ((F.map v).down.map φ)) φ := by
      have hmc : (F.map u).down.comp (F.map v).down = CatFunctor.id (F.obj b') := by
        have h1 := congrArg ULift.down (F.map_comp u v)
        have h2 := congrArg ULift.down (congrArg F.map huv)
        have h3 := congrArg ULift.down (F.map_id b')
        exact h1.symm.trans (h2.trans h3)
      change HEq (((F.map u).down.comp (F.map v).down).map φ) ((CatFunctor.id (F.obj b')).map φ)
      generalize hM : (F.map u).down.comp (F.map v).down = M
      rw [hM] at hmc; cases hmc; rfl
    have hc := comp_heq (congrArg (F.map u).down.obj hobj_vu).symm hobj_uv.symm rfl
      (reidx_heq hobj_uv rfl ((F.map u).down.map ψ)) (HEq.symm hfu_fv)
    exact eq_of_heq (HEq.trans hc hmap_id)
  · -- φ ∘ φ_inv = id: directly from hright!
    have hR2 : HEq ((Grothendieck F).comp ⟨u, φ⟩ ⟨v, ψ⟩).2 ((Grothendieck F).id ⟨b', y⟩).2 := by
      rw [hright]
    have hre1 := reidx_heq (congrArg (fun G => G.down.obj y) (F.map_comp u v)).symm rfl ((F.map u).down.map ψ)
    have hre2 := reidx_heq (congrArg (fun G => G.down.obj y) (F.map_id b')).symm rfl ((F.obj b').id y)
    have hc := comp_heq hobj_uv.symm rfl rfl (HEq.refl φ) (reidx_heq hobj_uv rfl ((F.map u).down.map ψ))
    have hc2 := comp_heq (congrArg (fun G => G.down.obj y) (F.map_comp u v)) rfl rfl (HEq.refl φ) hre1
    exact eq_of_heq (HEq.trans hc (HEq.trans (HEq.symm hc2) (HEq.trans hR2 hre2)))

private lemma part1 (A : SmallCat.{u₁}) (K : SmallCat.{u₂})
    (E : CatFunctor (ProdCat A K) (CatCat.{u})) :
    IsCoCartesianFibration (Grothendieck.proj (CurriedGrothendieck E)) ∧
    IsCoCartesianFibration (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) ∧
    (∃ Φ : CoCartIso (Grothendieck.proj (CurriedGrothendieck E))
             (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)),
      CatFunctor.comp (CatFunctor.comp (ProdCat.snd A K) (Grothendieck.proj E)) Φ.toFun =
        iteratedProjK E) ∧
    (∀ {p q : (Grothendieck E).Obj} (α : (Grothendieck E).Hom p q),
      IsCoCartesian (CatFunctor.comp (ProdCat.fst A K) (Grothendieck.proj E)) α ↔
        K.IsIso α.1.2 ∧ (E.obj q.1).IsIso α.2) := by
  refine ⟨grothendieck_isCoCartesianFibration (CurriedGrothendieck E),
    comp_isCoCartesianFibration (Grothendieck.proj E) (ProdCat.fst A K)
      (grothendieck_isCoCartesianFibration E) (prodCat_fst_isCoCartesianFibration A K),
    ⟨fubiniCoCartIso E, functor_ext rfl (fun _ => HEq.rfl)⟩, ?_⟩
  intro p q α
  constructor
  · intro hcc
    let Φ := fubiniCoCartIso E
    have hinv_cc : IsCoCartesian (Grothendieck.proj (CurriedGrothendieck E)) (Φ.invFun.map α) := by
      have h1 : (fubiniToFun E).map ((fubiniInvFun E).map α) = α := by
        cases p with | mk ak x => cases ak with | mk a k =>
        cases q with | mk ak' y => cases ak' with | mk a' k' =>
        cases α with | mk fu φ => cases fu with | mk f u =>
        apply congrArg (Sigma.mk (f, u))
        exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))
      exact Φ.reflects_cocart (Φ.invFun.map α) (by dsimp only [Φ, fubiniCoCartIso, mkCoCartIso]; rw [h1]; exact hcc)
    have hiso := (grothendieck_isCoCartesian_iff (CurriedGrothendieck E) (Φ.invFun.map α)).mp hinv_cc
    have ⟨hK, hE⟩ := grothendieck_isIso_iff (sliceFunctor E q.1.1) (Φ.invFun.map α).2 hiso
    exact ⟨hK, (isIso_reidx _ rfl α.2).mp hE⟩
  · rintro ⟨hK, hE⟩
    exact comp_isCoCartesian (Grothendieck.proj E) (ProdCat.fst A K) α
      ((grothendieck_isCoCartesian_iff E α).mpr hE)
      ((prodCat_fst_isCoCartesian_iff A K α.1).mpr hK)

-- ============================================================================
-- Section 4: Part (2) — Direct Answer to MO 504671
-- ============================================================================

private def unstraightenToEval (K : SmallCat.{u}) :
    CatFunctor (Grothendieck (UnstraightenFunctor K)) (Grothendieck (EvalFunctor K)) where
  obj p := ⟨(p.1, p.2.1), p.2.2⟩
  map α := ⟨(α.1, α.2.1), α.2.2⟩
  map_id p := by
    cases p with | mk F kx => cases kx with | mk k x =>
    refine sigma_heq (Prod.ext rfl ((unstraightenProjK K).map_id ⟨F, ⟨k, x⟩⟩)) ?_
    have hmid := reidx_heq
      (congrArg (fun G => G.down.obj ⟨k, x⟩) ((UnstraightenFunctor K).map_id F)).symm rfl
      ((Grothendieck F).id ⟨k, x⟩)
    have hstep : ∀ {p₁ : (Grothendieck F).Obj} (hp : p₁ = ⟨k, x⟩)
        (m₁ : (Grothendieck F).Hom p₁ ⟨k, x⟩) (m₂ : (Grothendieck F).Hom ⟨k, x⟩ ⟨k, x⟩),
        HEq m₁ m₂ → HEq m₁.2 m₂.2 := by
      intro p₁ hp m₁ m₂ hm; cases hp; cases eq_of_heq hm; rfl
    have hL := hstep (congrArg (fun G => G.down.obj ⟨k, x⟩) ((UnstraightenFunctor K).map_id F)) _ _ hmid
    have hR1 := reidx_heq (congrArg (fun G => G.down.obj x) (F.map_id k)).symm rfl ((F.obj k).id x)
    have hR2 := reidx_heq (congrArg (fun G => G.down.obj x) ((EvalFunctor K).map_id (F, k))).symm rfl ((F.obj k).id x)
    exact HEq.trans hL (HEq.trans hR1 (HEq.symm hR2))
  map_comp {p q r} β α := by
    cases p with | mk F₀ kx₀ => cases kx₀ with | mk k₀ x₀ =>
    cases q with | mk F₁ kx₁ => cases kx₁ with | mk k₁ x₁ =>
    cases r with | mk F₂ kx₂ => cases kx₂ with | mk k₂ x₂ =>
    cases β with | mk θ β2 => cases β2 with | mk v ψ =>
    cases α with | mk η α2 => cases α2 with | mk u φ =>
    refine sigma_heq (Prod.ext rfl (by
      have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck F₂).Obj}
          (hx : x₁ = x₂) (hy : y₁ = y₂) (m : (Grothendieck F₂).Hom x₁ y₁),
          HEq ((Grothendieck F₂).reidx hx hy m).1 m.1 :=
        fun hx hy _ => by cases hx; cases hy; rfl
      exact congrArg (K.comp v) (eq_of_heq (hfst
        (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((UnstraightenFunctor K).map_comp θ η)).symm rfl
        (((UnstraightenFunctor K).map θ).down.map ⟨u, φ⟩))))) ?_
    have hmid := reidx_heq
      (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((UnstraightenFunctor K).map_comp θ η)).symm rfl
      (((UnstraightenFunctor K).map θ).down.map ⟨u, φ⟩)
    have hstep : ∀ {p₁ : (Grothendieck F₂).Obj} (hp : p₁ = ⟨k₀, (θ.app k₀).down.obj ((η.app k₀).down.obj x₀)⟩)
        (m₁ : (Grothendieck F₂).Hom p₁ ⟨k₁, (θ.app k₁).down.obj x₁⟩)
        (m₂ : (Grothendieck F₂).Hom ⟨k₀, (θ.app k₀).down.obj ((η.app k₀).down.obj x₀)⟩ ⟨k₁, (θ.app k₁).down.obj x₁⟩),
        HEq m₁ m₂ → HEq m₁.2 m₂.2 := by
      intro p₁ hp m₁ m₂ hm; cases hp; cases eq_of_heq hm; rfl
    have hinner1 := hstep (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((UnstraightenFunctor K).map_comp θ η)) _ _ hmid
    have hinner2 := reidx_heq (congrArg (fun H => H.down.obj ((η.app k₀).down.obj x₀)) (θ.naturality u)) rfl
      ((θ.app k₁).down.map φ)
    let m := (Grothendieck F₂).reidx
      (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((UnstraightenFunctor K).map_comp θ η)).symm rfl
      (((UnstraightenFunctor K).map θ).down.map ⟨u, φ⟩)
    have hL1 := reidx_heq
      (congrArg (fun G => G.down.obj (((UnstraightenFunctor K).map ((FunCat K CatCat).comp θ η)).down.obj ⟨k₀, x₀⟩).2)
        (F₂.map_comp v m.1)).symm rfl
      ((F₂.map v).down.map m.2)
    have hL2 := map_heq (F₂.map v).down
      (by
        have hobj_eq : ∀ {p₁ p₂ : (Grothendieck F₂).Obj} (hp : p₁ = p₂)
            {m₁ : (Grothendieck F₂).Hom p₁ ⟨k₁, (θ.app k₁).down.obj x₁⟩}
            {m₂ : (Grothendieck F₂).Hom p₂ ⟨k₁, (θ.app k₁).down.obj x₁⟩},
            HEq m₁ m₂ → (F₂.map m₁.1).down.obj p₁.2 = (F₂.map m₂.1).down.obj p₂.2 := by
          intro p₁ p₂ hp m₁ m₂ hm; cases hp; cases eq_of_heq hm; rfl
        exact (hobj_eq (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((UnstraightenFunctor K).map_comp θ η)) hmid).trans
          (congrArg (fun H => H.down.obj ((η.app k₀).down.obj x₀)) (θ.naturality u)).symm)
      rfl (HEq.trans hinner1 hinner2)
    have hR1 := reidx_heq
      (congrArg (fun G => G.down.obj x₀) ((EvalFunctor K).map_comp (X := (F₀, k₀)) (Y := (F₁, k₁)) (Z := (F₂, k₂)) (θ, v) (η, u))).symm rfl
      (((EvalFunctor K).map (X := (F₁, k₁)) (Y := (F₂, k₂)) (θ, v)).down.map φ)
    have hdom : (F₂.map (K.comp v m.1)).down.obj ((CatNatTrans.comp θ η).app k₀ |>.down.obj x₀) =
        ((EvalFunctor K).map (X := (F₀, k₀)) (Y := (F₂, k₂)) (CatNatTrans.comp θ η, K.comp v u)).down.obj x₀ := by
      have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck F₂).Obj}
          (hx : x₁ = x₂) (hy : y₁ = y₂) (m : (Grothendieck F₂).Hom x₁ y₁),
          HEq ((Grothendieck F₂).reidx hx hy m).1 m.1 :=
        fun hx hy _ => by cases hx; cases hy; rfl
      have hk : K.comp v m.1 = K.comp v u :=
        congrArg (K.comp v) (eq_of_heq (hfst
          (congrArg (fun G => G.down.obj ⟨k₀, x₀⟩) ((UnstraightenFunctor K).map_comp θ η)).symm rfl
          (((UnstraightenFunctor K).map θ).down.map ⟨u, φ⟩)))
      rw [hk]; rfl
    exact comp_heq hdom rfl rfl (HEq.refl ψ) (HEq.trans hL1 (HEq.trans hL2 (HEq.symm hR1)))

private def evalToUnstraighten (K : SmallCat.{u}) :
    CatFunctor (Grothendieck (EvalFunctor K)) (Grothendieck (UnstraightenFunctor K)) where
  obj p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  map β := ⟨β.1.1, ⟨β.1.2, β.2⟩⟩
  map_id p := by
    cases p with | mk Fk x => cases Fk with | mk F k =>
    apply congrArg (Sigma.mk (CatNatTrans.id F))
    refine sigma_heq (by
      have hfst : ∀ {x₁ x₂ y₁ y₂ : (Grothendieck F).Obj}
          (hx : x₁ = x₂) (hy : y₁ = y₂) (m : (Grothendieck F).Hom x₁ y₁),
          HEq ((Grothendieck F).reidx hx hy m).1 m.1 :=
        fun hx hy _ => by cases hx; cases hy; rfl
      exact (eq_of_heq (hfst
        (congrArg (fun G => G.down.obj ⟨k, x⟩) ((UnstraightenFunctor K).map_id F)).symm rfl
        ((Grothendieck F).id ⟨k, x⟩))).symm) ?_
    have hL := reidx_heq (congrArg (fun G => G.down.obj x) ((EvalFunctor K).map_id (F, k))).symm rfl ((F.obj k).id x)
    have hmid := reidx_heq (congrArg (fun G => G.down.obj ⟨k, x⟩) ((UnstraightenFunctor K).map_id F)).symm rfl
      ((Grothendieck F).id ⟨k, x⟩)
    have hstep : ∀ {p₁ : (Grothendieck F).Obj} (hp : p₁ = ⟨k, x⟩)
        (m₁ : (Grothendieck F).Hom p₁ ⟨k, x⟩) (m₂ : (Grothendieck F).Hom ⟨k, x⟩ ⟨k, x⟩),
        HEq m₁ m₂ → HEq m₁.2 m₂.2 := by
      intro p₁ hp m₁ m₂ hm; cases hp; cases eq_of_heq hm; rfl
    have hR1 := hstep (congrArg (fun G => G.down.obj ⟨k, x⟩) ((UnstraightenFunctor K).map_id F)) _ _ hmid
    have hR2 := reidx_heq (congrArg (fun G => G.down.obj x) (F.map_id k)).symm rfl ((F.obj k).id x)
    exact HEq.trans hL (HEq.symm (HEq.trans hR1 hR2))
  map_comp {p q r} γ β := by
    have hto_inj : ∀ {x y : (Grothendieck (UnstraightenFunctor K)).Obj}
        (m₁ m₂ : (Grothendieck (UnstraightenFunctor K)).Hom x y),
        (unstraightenToEval K).map m₁ = (unstraightenToEval K).map m₂ → m₁ = m₂ := by
      intro x y m₁ m₂ h
      cases x with | mk F kx => cases kx with | mk k x =>
      cases y with | mk G ky => cases ky with | mk k' y =>
      cases m₁ with | mk η₁ m₁' => cases m₁' with | mk u₁ φ₁ =>
      cases m₂ with | mk η₂ m₂' => cases m₂' with | mk u₂ φ₂ =>
      have h1 : (η₁, u₁) = (η₂, u₂) := congrArg Sigma.fst h
      have hη : η₁ = η₂ := congrArg Prod.fst h1
      have hu : u₁ = u₂ := congrArg Prod.snd h1
      subst hη; subst hu
      have h2 : φ₁ = φ₂ := by
        have h' : (⟨(η₁, u₁), φ₁⟩ : (Grothendieck (EvalFunctor K)).Hom ⟨(F, k), x⟩ ⟨(G, k'), y⟩) = ⟨(η₁, u₁), φ₂⟩ := h
        exact eq_of_heq (by cases h'; exact HEq.rfl)
      subst h2; rfl
    apply hto_inj
    rw [(unstraightenToEval K).map_comp]
    cases p with | mk Fk₀ x₀ => cases Fk₀ with | mk F₀ k₀ =>
    cases q with | mk Fk₁ x₁ => cases Fk₁ with | mk F₁ k₁ =>
    cases r with | mk Fk₂ x₂ => cases Fk₂ with | mk F₂ k₂ =>
    cases γ with | mk θv ψ => cases θv with | mk θ v =>
    cases β with | mk ηu φ => cases ηu with | mk η u =>
    rfl

private def unstraightenCoCartIso (K : SmallCat.{u}) :
    CoCartIso (Grothendieck.proj (UnstraightenFunctor K))
      (CatFunctor.comp (ProdCat.fst (FunCat K (CatCat.{u})) K)
        (Grothendieck.proj (EvalFunctor K))) :=
  mkCoCartIso (unstraightenToEval K) (evalToUnstraighten K)
    (functor_ext (by funext p; cases p with | mk F kx => cases kx; rfl) (by
      intro p q α
      cases p with | mk F kx => cases kx with | mk k x =>
      cases q with | mk G ky => cases ky with | mk k' y =>
      cases α with | mk η α' => cases α' with | mk u φ => rfl))
    (functor_ext (by funext p; cases p with | mk Fk x => cases Fk; rfl) (by
      intro p q β
      cases p with | mk Fk x => cases Fk with | mk F k =>
      cases q with | mk Gk' y => cases Gk' with | mk G k' =>
      cases β with | mk ηu φ => cases ηu with | mk η u => rfl))
    (functor_ext rfl (fun _ => HEq.rfl))
    (functor_ext rfl (fun _ => HEq.rfl))

-- Generic fiber isomorphism: FiberCat (Grothendieck.proj G) b ≅ G.obj b
private def grothendieckFiberMap {B : SmallCat.{u₁}} (G : CatFunctor B (CatCat.{u})) (b : B.Obj)
    {x y : (FiberCat (Grothendieck.proj G) b).Obj}
    (f : (FiberCat (Grothendieck.proj G) b).Hom x y) :
    (G.obj b).Hom (x.2 ▸ x.1.2) (y.2 ▸ y.1.2) :=
  match x, y, f with
  | ⟨⟨_, x⟩, rfl⟩, ⟨⟨_, _⟩, rfl⟩, ⟨⟨u, φ⟩, hf⟩ =>
    (G.obj b).reidx
      (by
        have hu : u = B.id b := hf
        rw [hu]; exact congrArg (fun H => H.down.obj x) (G.map_id b))
      rfl φ

private def grothendieckFiberIso {B : SmallCat.{u₁}} (G : CatFunctor B (CatCat.{u})) (b : B.Obj) :
    CatIso (FiberCat (Grothendieck.proj G) b) (G.obj b) where
  toFun := {
    obj := fun x => x.2 ▸ x.1.2
    map := fun f => grothendieckFiberMap G b f
    map_id := fun x => by
      cases x with | mk px hx => cases px with | mk bx x =>
      dsimp only [Grothendieck.proj] at hx; subst hx
      exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _))
    map_comp := fun {x y z} g f => by
      cases x with | mk px hx => cases px with | mk bx x =>
      cases y with | mk py hy => cases py with | mk by_ y =>
      cases z with | mk pz hz => cases pz with | mk bz z =>
      dsimp only [Grothendieck.proj] at hx hy hz
      cases hx; cases hy; cases hz
      cases g with | mk g1 hg => cases g1 with | mk u ψ =>
      cases f with | mk f1 hf => cases f1 with | mk v φ =>
      have hu : u = B.id b := hg
      have hv : v = B.id b := hf
      subst hu; subst hv
      have hid : (G.map (B.id b)).down = CatFunctor.id (G.obj b) :=
        congrArg ULift.down (G.map_id b)
      have hmap_id : HEq ((G.map (B.id b)).down.map φ) φ := by
        have h : ∀ (M : CatFunctor (G.obj b) (G.obj b)) (hM : M = CatFunctor.id (G.obj b))
            {a c : (G.obj b).Obj} (m : (G.obj b).Hom a c), HEq (M.map m) m := by
          intro M hM a c m; subst hM; rfl
        exact h (G.map (B.id b)).down hid φ
      apply eq_of_heq
      have hdom : (G.map (B.comp (B.id b) (B.id b))).down.obj x = x := by
        rw [B.id_comp]; exact congrArg (fun H => H.down.obj x) (G.map_id b)
      have hdom_y : (G.map (B.id b)).down.obj y = y :=
        congrArg (fun H => H.down.obj y) (G.map_id b)
      have hdom_x : (G.map (B.id b)).down.obj x = x :=
        congrArg (fun H => H.down.obj x) (G.map_id b)
      have hL1 := reidx_heq hdom rfl ((Grothendieck G).comp (⟨B.id b, ψ⟩ : (Grothendieck G).Hom ⟨b, y⟩ ⟨b, z⟩)
        (⟨B.id b, φ⟩ : (Grothendieck G).Hom ⟨b, x⟩ ⟨b, y⟩)).2
      have hre := reidx_heq (congrArg (fun H => H.down.obj x) (G.map_comp (B.id b) (B.id b))).symm rfl
        ((G.map (B.id b)).down.map φ)
      have hR1 := reidx_heq hdom_y rfl ψ
      have hR2 := reidx_heq hdom_x rfl φ
      exact HEq.trans hL1 (comp_heq hdom hdom_y rfl (HEq.symm hR1) (HEq.trans hre (HEq.trans hmap_id (HEq.symm hR2))))
  }
  invFun := {
    obj := fun x => ⟨⟨b, x⟩, rfl⟩
    map := fun {x y} φ => ⟨⟨B.id b, (G.obj b).reidx (congrArg (fun H => H.down.obj x) (G.map_id b)).symm rfl φ⟩, rfl⟩
    map_id := fun _ => rfl
    map_comp := fun {x y z} ψ φ => by
      apply Subtype.ext
      refine sigma_heq (B.id_comp (B.id b)).symm ?_
      have hid : (G.map (B.id b)).down = CatFunctor.id (G.obj b) :=
        congrArg ULift.down (G.map_id b)
      have hL := reidx_heq (congrArg (fun H => H.down.obj x) (G.map_id b)).symm rfl ((G.obj b).comp ψ φ)
      have hR1 := reidx_heq (congrArg (fun H => H.down.obj y) (G.map_id b)).symm rfl ψ
      have hR2a := reidx_heq (congrArg (fun H => H.down.obj x) (G.map_comp (B.id b) (B.id b))).symm rfl
        ((G.map (B.id b)).down.map ((G.obj b).reidx (congrArg (fun H => H.down.obj x) (G.map_id b)).symm rfl φ))
      have hR2b : HEq ((G.map (B.id b)).down.map ((G.obj b).reidx (congrArg (fun H => H.down.obj x) (G.map_id b)).symm rfl φ)) φ := by
        have h1 := map_heq (G.map (B.id b)).down (congrArg (fun H => H.down.obj x) (G.map_id b)) rfl
          (reidx_heq (congrArg (fun H => H.down.obj x) (G.map_id b)).symm rfl φ)
        have h2 : HEq ((G.map (B.id b)).down.map φ) φ := by
          generalize hM : (G.map (B.id b)).down = M
          rw [hM] at hid; cases hid; rfl
        exact HEq.trans h1 h2
      have hdom : (G.map (B.comp (B.id b) (B.id b))).down.obj x = x := by
        rw [B.id_comp]; exact congrArg (fun H => H.down.obj x) (G.map_id b)
      have hdom_y : (G.map (B.id b)).down.obj y = y :=
        congrArg (fun H => H.down.obj y) (G.map_id b)
      exact HEq.trans hL (HEq.symm (comp_heq hdom hdom_y rfl hR1 (HEq.trans hR2a hR2b)))
  }
  left_inv := functor_ext (by
    funext x; cases x with | mk px hx => cases px with | mk bx x =>
    dsimp only [Grothendieck.proj] at hx; subst hx; rfl) (by
    intro x y f
    cases x with | mk px hx => cases px with | mk bx x =>
    cases y with | mk py hy => cases py with | mk by_ y =>
    dsimp only [Grothendieck.proj] at hx hy; cases hx; cases hy
    cases f with | mk f1 hf => cases f1 with | mk u φ =>
    have hu : u = B.id b := hf; subst hu
    apply heq_of_eq; apply Subtype.ext; apply congrArg (Sigma.mk (B.id b))
    exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _)))
  right_inv := functor_ext rfl (by
    intro x y φ
    apply heq_of_eq
    exact eq_of_heq (HEq.trans (reidx_heq _ rfl _) (reidx_heq _ rfl _)))

-- Any CoCartIso over B induces a CatIso on FiberCat over any b : B.Obj
private def fiberIsoOfCoCartIso {E₁ : SmallCat.{u₁}} {E₂ : SmallCat.{u₂}} {B : SmallCat.{u₃}}
    {p₁ : CatFunctor E₁ B} {p₂ : CatFunctor E₂ B}
    (Φ : CoCartIso p₁ p₂) (b : B.Obj) :
    CatIso (FiberCat p₂ b) (FiberCat p₁ b) where
  toFun := {
    obj := fun x => ⟨Φ.invFun.obj x.1, (congrArg (fun G => G.obj x.1) Φ.comm_inv).trans x.2⟩
    map := fun {x y} f => ⟨Φ.invFun.map f.1, by
      have hp1 : HEq (p₁.map (Φ.invFun.map f.1)) (p₂.map f.1) := by
        change HEq ((CatFunctor.comp p₁ Φ.invFun).map f.1) (p₂.map f.1)
        have h := Φ.comm_inv
        generalize hM : CatFunctor.comp p₁ Φ.invFun = M
        rw [hM] at h; cases h; rfl
      exact eq_of_heq (HEq.trans (reidx_heq _ _ _) (HEq.trans hp1 (HEq.trans (HEq.symm (reidx_heq _ _ _)) (heq_of_eq f.2))))⟩
    map_id := fun x => Subtype.ext (Φ.invFun.map_id x.1)
    map_comp := fun g f => Subtype.ext (Φ.invFun.map_comp g.1 f.1)
  }
  invFun := {
    obj := fun x => ⟨Φ.toFun.obj x.1, (congrArg (fun G => G.obj x.1) Φ.comm_to).trans x.2⟩
    map := fun {x y} f => ⟨Φ.toFun.map f.1, by
      have hp2 : HEq (p₂.map (Φ.toFun.map f.1)) (p₁.map f.1) := by
        change HEq ((CatFunctor.comp p₂ Φ.toFun).map f.1) (p₁.map f.1)
        have h := Φ.comm_to
        generalize hM : CatFunctor.comp p₂ Φ.toFun = M
        rw [hM] at h; cases h; rfl
      exact eq_of_heq (HEq.trans (reidx_heq _ _ _) (HEq.trans hp2 (HEq.trans (HEq.symm (reidx_heq _ _ _)) (heq_of_eq f.2))))⟩
    map_id := fun x => Subtype.ext (Φ.toFun.map_id x.1)
    map_comp := fun g f => Subtype.ext (Φ.toFun.map_comp g.1 f.1)
  }
  left_inv := functor_ext (by
    funext x; apply Subtype.ext
    exact congrArg (fun G => G.obj x.1) Φ.right_inv) (by
    intro x y f
    have hmap : HEq (Φ.toFun.map (Φ.invFun.map f.1)) f.1 := by
      change HEq ((CatFunctor.comp Φ.toFun Φ.invFun).map f.1) ((CatFunctor.id E₂).map f.1)
      have h := Φ.right_inv
      generalize hM : CatFunctor.comp Φ.toFun Φ.invFun = M
      rw [hM] at h; cases h; rfl
    have hsub : ∀ {a₁ a₂ b₁ b₂ : (FiberCat p₂ b).Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (m₁ : (FiberCat p₂ b).Hom a₁ b₁) (m₂ : (FiberCat p₂ b).Hom a₂ b₂),
        HEq m₁.1 m₂.1 → HEq m₁ m₂ := by
      intro a₁ a₂ b₁ b₂ ha hb m₁ m₂ hm
      cases ha; cases hb; exact heq_of_eq (Subtype.ext (eq_of_heq hm))
    exact hsub (Subtype.ext (congrArg (fun G => G.obj x.1) Φ.right_inv))
      (Subtype.ext (congrArg (fun G => G.obj y.1) Φ.right_inv)) _ _ hmap)
  right_inv := functor_ext (by
    funext x; apply Subtype.ext
    exact congrArg (fun G => G.obj x.1) Φ.left_inv) (by
    intro x y f
    have hmap : HEq (Φ.invFun.map (Φ.toFun.map f.1)) f.1 := by
      change HEq ((CatFunctor.comp Φ.invFun Φ.toFun).map f.1) ((CatFunctor.id E₁).map f.1)
      have h := Φ.left_inv
      generalize hM : CatFunctor.comp Φ.invFun Φ.toFun = M
      rw [hM] at h; cases h; rfl
    have hsub : ∀ {a₁ a₂ b₁ b₂ : (FiberCat p₁ b).Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (m₁ : (FiberCat p₁ b).Hom a₁ b₁) (m₂ : (FiberCat p₁ b).Hom a₂ b₂),
        HEq m₁.1 m₂.1 → HEq m₁ m₂ := by
      intro a₁ a₂ b₁ b₂ ha hb m₁ m₂ hm
      cases ha; cases hb; exact heq_of_eq (Subtype.ext (eq_of_heq hm))
    exact hsub (Subtype.ext (congrArg (fun G => G.obj x.1) Φ.left_inv))
      (Subtype.ext (congrArg (fun G => G.obj y.1) Φ.left_inv)) _ _ hmap)

private def catIsoComp {C : SmallCat.{u₁}} {D : SmallCat.{u₂}} {E : SmallCat.{u₃}}
    (e₂ : CatIso D E) (e₁ : CatIso C D) : CatIso C E where
  toFun := CatFunctor.comp e₂.toFun e₁.toFun
  invFun := CatFunctor.comp e₁.invFun e₂.invFun
  left_inv := functor_ext (by
    funext x
    have h2 : e₂.invFun.obj (e₂.toFun.obj (e₁.toFun.obj x)) = e₁.toFun.obj x :=
      congrArg (fun G => G.obj (e₁.toFun.obj x)) e₂.left_inv
    have h1 : e₁.invFun.obj (e₁.toFun.obj x) = x :=
      congrArg (fun G => G.obj x) e₁.left_inv
    exact (congrArg e₁.invFun.obj h2).trans h1) (by
    intro x y f
    have h2 : HEq (e₂.invFun.map (e₂.toFun.map (e₁.toFun.map f))) (e₁.toFun.map f) := by
      change HEq ((CatFunctor.comp e₂.invFun e₂.toFun).map (e₁.toFun.map f)) ((CatFunctor.id D).map (e₁.toFun.map f))
      have h := e₂.left_inv; generalize hM : CatFunctor.comp e₂.invFun e₂.toFun = M
      rw [hM] at h; cases h; rfl
    have h1 : HEq (e₁.invFun.map (e₁.toFun.map f)) f := by
      change HEq ((CatFunctor.comp e₁.invFun e₁.toFun).map f) ((CatFunctor.id C).map f)
      have h := e₁.left_inv; generalize hM : CatFunctor.comp e₁.invFun e₁.toFun = M
      rw [hM] at h; cases h; rfl
    dsimp only [CatFunctor.comp, CatFunctor.id]
    exact HEq.trans (map_heq e₁.invFun
      (congrArg (fun G => G.obj (e₁.toFun.obj x)) e₂.left_inv)
      (congrArg (fun G => G.obj (e₁.toFun.obj y)) e₂.left_inv) h2) h1)
  right_inv := functor_ext (by
    funext x
    have h1 : e₁.toFun.obj (e₁.invFun.obj (e₂.invFun.obj x)) = e₂.invFun.obj x :=
      congrArg (fun G => G.obj (e₂.invFun.obj x)) e₁.right_inv
    have h2 : e₂.toFun.obj (e₂.invFun.obj x) = x :=
      congrArg (fun G => G.obj x) e₂.right_inv
    exact (congrArg e₂.toFun.obj h1).trans h2) (by
    intro x y f
    have h1 : HEq (e₁.toFun.map (e₁.invFun.map (e₂.invFun.map f))) (e₂.invFun.map f) := by
      change HEq ((CatFunctor.comp e₁.toFun e₁.invFun).map (e₂.invFun.map f)) ((CatFunctor.id D).map (e₂.invFun.map f))
      have h := e₁.right_inv; generalize hM : CatFunctor.comp e₁.toFun e₁.invFun = M
      rw [hM] at h; cases h; rfl
    have h2 : HEq (e₂.toFun.map (e₂.invFun.map f)) f := by
      change HEq ((CatFunctor.comp e₂.toFun e₂.invFun).map f) ((CatFunctor.id E).map f)
      have h := e₂.right_inv; generalize hM : CatFunctor.comp e₂.toFun e₂.invFun = M
      rw [hM] at h; cases h; rfl
    dsimp only [CatFunctor.comp, CatFunctor.id]
    exact HEq.trans (map_heq e₂.toFun
      (congrArg (fun G => G.obj (e₂.invFun.obj x)) e₁.right_inv)
      (congrArg (fun G => G.obj (e₂.invFun.obj y)) e₁.right_inv) h1) h2)

private lemma part2 (K : SmallCat.{u}) :
    IsCoCartesianFibration (Grothendieck.proj (UnstraightenFunctor K)) ∧
    IsCoCartesianFibration
      (CatFunctor.comp (ProdCat.fst (FunCat K (CatCat.{u})) K)
        (Grothendieck.proj (EvalFunctor K))) ∧
    (∃ Φ : CoCartIso (Grothendieck.proj (UnstraightenFunctor K))
             (CatFunctor.comp (ProdCat.fst (FunCat K (CatCat.{u})) K)
               (Grothendieck.proj (EvalFunctor K))),
      CatFunctor.comp
        (CatFunctor.comp (ProdCat.snd (FunCat K (CatCat.{u})) K)
          (Grothendieck.proj (EvalFunctor K)))
        Φ.toFun = unstraightenProjK K) ∧
    (∀ (F : (FunCat K (CatCat.{u})).Obj),
      Nonempty (CatIso (FiberCat (Grothendieck.proj (UnstraightenFunctor K)) F)
        (Grothendieck F)) ∧
      Nonempty (CatIso
        (FiberCat
          (CatFunctor.comp (ProdCat.fst (FunCat K (CatCat.{u})) K)
            (Grothendieck.proj (EvalFunctor K))) F)
        (Grothendieck F))) := by
  refine ⟨grothendieck_isCoCartesianFibration (UnstraightenFunctor K),
    comp_isCoCartesianFibration (Grothendieck.proj (EvalFunctor K))
      (ProdCat.fst (FunCat K (CatCat.{u})) K)
      (grothendieck_isCoCartesianFibration (EvalFunctor K))
      (prodCat_fst_isCoCartesianFibration (FunCat K (CatCat.{u})) K),
    ⟨unstraightenCoCartIso K, functor_ext rfl (fun _ => HEq.rfl)⟩, ?_⟩
  intro F
  let e1 := grothendieckFiberIso (UnstraightenFunctor K) F
  let e2 := catIsoComp e1 (fiberIsoOfCoCartIso (unstraightenCoCartIso K) F)
  exact ⟨⟨e1⟩, ⟨e2⟩⟩

-- ============================================================================
-- Section 5: Part (4) — Concrete Witness over WalkingArrow
-- ============================================================================

private def unitCat : SmallCat.{0} where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def constUnitFun : CatFunctor WalkingArrow (CatCat.{0}) where
  obj _ := unitCat
  map _ := ULift.up (CatFunctor.id unitCat)
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma part4 :
    ∃ (p q₁ q₂ : (Grothendieck (EvalFunctor WalkingArrow)).Obj)
      (φ₁ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₁)
      (φ₂ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₂),
      IsCoCartesian (Grothendieck.proj (EvalFunctor WalkingArrow)) φ₁ ∧
      IsCoCartesian
        (CatFunctor.comp (ProdCat.fst (FunCat WalkingArrow (CatCat.{0})) WalkingArrow)
          (Grothendieck.proj (EvalFunctor WalkingArrow))) φ₁ ∧
      IsCoCartesian (Grothendieck.proj (EvalFunctor WalkingArrow)) φ₂ ∧
      ¬ IsCoCartesian
        (CatFunctor.comp (ProdCat.fst (FunCat WalkingArrow (CatCat.{0})) WalkingArrow)
          (Grothendieck.proj (EvalFunctor WalkingArrow))) φ₂ := by
  let p : (Grothendieck (EvalFunctor WalkingArrow)).Obj := ⟨(constUnitFun, false), PUnit.unit⟩
  let q₁ : (Grothendieck (EvalFunctor WalkingArrow)).Obj := ⟨(constUnitFun, false), PUnit.unit⟩
  let q₂ : (Grothendieck (EvalFunctor WalkingArrow)).Obj := ⟨(constUnitFun, true), PUnit.unit⟩
  let φ₁ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₁ :=
    ⟨(CatNatTrans.id constUnitFun, WalkingArrow.id false), PUnit.unit⟩
  let φ₂ : (Grothendieck (EvalFunctor WalkingArrow)).Hom p q₂ :=
    ⟨(CatNatTrans.id constUnitFun, ⟨Or.inl rfl⟩), PUnit.unit⟩
  refine ⟨p, q₁, q₂, φ₁, φ₂, ?_, ?_, ?_, ?_⟩
  · exact (grothendieck_isCoCartesian_iff (EvalFunctor WalkingArrow) φ₁).mpr (isIso_id unitCat PUnit.unit)
  · exact ((part1 (FunCat WalkingArrow (CatCat.{0})) WalkingArrow (EvalFunctor WalkingArrow)).2.2.2 φ₁).mpr
      ⟨isIso_id WalkingArrow false, isIso_id unitCat PUnit.unit⟩
  · exact (grothendieck_isCoCartesian_iff (EvalFunctor WalkingArrow) φ₂).mpr (isIso_id unitCat PUnit.unit)
  · intro hcc
    have hK := ((part1 (FunCat WalkingArrow (CatCat.{0})) WalkingArrow (EvalFunctor WalkingArrow)).2.2.2 φ₂).mp hcc |>.1
    rcases hK with ⟨g, _, _⟩
    rcases g.down with h | h <;> exact Bool.noConfusion h

end OMA_mo_504671

theorem OMA.solution : type_of% @OMA.S_mo_504671.main := by
  exact ⟨OMA_mo_504671.part1,
         OMA_mo_504671.part2,
         ⟨OMA_mo_504671.comp_isCoCartesianFibration, OMA_mo_504671.grothendieck_isCoCartesian_iff⟩,
         OMA_mo_504671.part4⟩
