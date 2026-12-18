import OMAStatements.S_mo_395357

namespace OMA.S_mo_395357

/-! ## Helper lemmas for Categories, Isos, and Functors -/

private lemma iso_inv_unique (C : Cat) {X Y : C.Obj} {f : C.Hom X Y} {g1 g2 : C.Hom Y X}
    (h1 : C.comp f g1 = C.id X) (h2 : C.comp g2 f = C.id Y) : g1 = g2 := by
  calc g1 = C.comp (C.id Y) g1 := (C.id_comp g1).symm
    _ = C.comp (C.comp g2 f) g1 := by rw [h2]
    _ = C.comp g2 (C.comp f g1) := C.comp_assoc g2 f g1
    _ = C.comp g2 (C.id X) := by rw [h1]
    _ = g2 := C.comp_id g2

private lemma isIso_comp (C : Cat) {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z}
    (hf : IsIso C f) (hg : IsIso C g) : IsIso C (C.comp f g) := by
  obtain ⟨f', hf1, hf2⟩ := hf
  obtain ⟨g', hg1, hg2⟩ := hg
  refine ⟨C.comp g' f', ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc g g' f', hg1, C.id_comp, hf1]
  · rw [C.comp_assoc, ← C.comp_assoc f' f g, hf2, C.id_comp, hg2]

private lemma isIso_of_isoInv (C : Cat) {X Y : C.Obj} {f : C.Hom X Y} (h : IsoInv C f) :
    IsIso C f :=
  ⟨h.inv, h.hom_inv, h.inv_hom⟩

private lemma isIso_inv (C : Cat) {X Y : C.Obj} {f : C.Hom X Y} (h : IsoInv C f) :
    IsIso C h.inv :=
  ⟨f, h.inv_hom, h.hom_inv⟩

private lemma functor_ext {C D : Cat} {F G : Functor C D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ {X Y : C.Obj} (f : C.Hom X Y),
      F.map f = (hobj X).symm ▸ (hobj Y).symm ▸ G.map f) : F = G := by
  cases F with | mk obj1 map1 _ _ =>
  cases G with | mk obj2 map2 _ _ =>
  have h1 : obj1 = obj2 := funext hobj
  subst h1
  congr
  funext X Y f
  exact hmap f

private lemma natTrans_ext {C D : Cat} {F G : Functor C D} {α β : NatTrans F G}
    (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β
  congr
  funext X
  exact h X

/-! ## Part 1: Adjunction–Reflection Equivalence -/

private theorem part1 {C D : Cat} {F : Functor C D} {G : Functor D C} (A : Adjunction F G) :
    (IsFullyFaithful G ↔ ∀ Y : D.Obj, IsIso D (A.counit.app Y)) ∧
    (IsFullyFaithful F ↔ ∀ X : C.Obj, IsIso C (A.unit.app X)) := by
  constructor
  · constructor
    · intro hG Y
      obtain ⟨g, hg⟩ := (hG Y (F.obj (G.obj Y))).2 (A.unit.app (G.obj Y))
      refine ⟨g, ?_, ?_⟩
      · exact (A.counit.natural g).symm.trans <|
          (congrArg (fun x => D.comp x _) (congrArg F.map hg)).trans (A.left_triangle (G.obj Y))
      · apply (hG Y Y).1
        exact (G.map_comp _ _).trans <|
          (congrArg (fun x => C.comp x _) hg).trans <| (A.right_triangle Y).trans (G.map_id Y).symm
    · intro hε Y1 Y2
      obtain ⟨g1, hg1a, hg1b⟩ := hε Y1
      obtain ⟨g2, hg2a, hg2b⟩ := hε Y2
      constructor
      · intro f1 f2 hf
        have h1 : D.comp (A.counit.app Y1) f1 = D.comp (A.counit.app Y1) f2 :=
          (A.counit.natural f1).symm.trans <| (congrArg (fun x => D.comp x _) (congrArg F.map hf)).trans (A.counit.natural f2)
        exact (D.id_comp f1).symm.trans <|
          (congrArg (fun x => D.comp x f1) hg1b.symm).trans <|
          (D.comp_assoc _ _ _).trans <|
          (congrArg (D.comp g1) h1).trans <|
          (D.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => D.comp x f2) hg1b).trans (D.id_comp f2)
      · intro h
        refine ⟨D.comp g1 (D.comp (F.map h) (A.counit.app Y2)), ?_⟩
        have hGg1 : G.map g1 = A.unit.app (G.obj Y1) := by
          apply iso_inv_unique C (f := G.map (A.counit.app Y1))
          · exact (G.map_comp _ _).symm.trans <| (congrArg G.map hg1a).trans (G.map_id _)
          · exact A.right_triangle Y1
        exact (G.map_comp _ _).trans <|
          (congrArg (fun x => C.comp x _) hGg1).trans <|
          (congrArg (C.comp _) (G.map_comp _ _)).trans <|
          (C.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => C.comp x _) (A.unit.natural h).symm).trans <|
          (C.comp_assoc _ _ _).trans <|
          (congrArg (C.comp h) (A.right_triangle Y2)).trans (C.comp_id h)
  · constructor
    · intro hF X
      obtain ⟨g, hg⟩ := (hF (G.obj (F.obj X)) X).2 (A.counit.app (F.obj X))
      refine ⟨g, ?_, ?_⟩
      · apply (hF X X).1
        exact (F.map_comp _ _).trans <|
          (congrArg (D.comp _) hg).trans <| (A.left_triangle X).trans (F.map_id X).symm
      · exact (A.unit.natural g).trans <|
          (congrArg (C.comp _) (congrArg G.map hg)).trans (A.right_triangle (F.obj X))
    · intro hη X1 X2
      obtain ⟨g1, hg1a, hg1b⟩ := hη X1
      obtain ⟨g2, hg2a, hg2b⟩ := hη X2
      constructor
      · intro f1 f2 hf
        have h1 : C.comp f1 (A.unit.app X2) = C.comp f2 (A.unit.app X2) :=
          (A.unit.natural f1).trans <| (congrArg (C.comp _) (congrArg G.map hf)).trans (A.unit.natural f2).symm
        exact (C.comp_id f1).symm.trans <|
          (congrArg (C.comp f1) hg2a.symm).trans <|
          (C.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => C.comp x g2) h1).trans <|
          (C.comp_assoc _ _ _).trans <|
          (congrArg (C.comp f2) hg2a).trans (C.comp_id f2)
      · intro h
        refine ⟨C.comp (A.unit.app X1) (C.comp (G.map h) g2), ?_⟩
        have hFg2 : F.map g2 = A.counit.app (F.obj X2) := by
          symm
          apply iso_inv_unique D (f := F.map (A.unit.app X2))
          · exact A.left_triangle X2
          · exact (F.map_comp _ _).symm.trans <| (congrArg F.map hg2b).trans (F.map_id _)
        exact (F.map_comp _ _).trans <|
          (congrArg (D.comp _) ((F.map_comp _ _).trans (congrArg (D.comp _) hFg2))).trans <|
          (congrArg (D.comp _) (A.counit.natural h)).trans <|
          (D.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => D.comp x h) (A.left_triangle X1)).trans (D.id_comp h)

/-! ## Part 2: Non-Enriched Quillen Adjunctions & Bousfield Localizations -/

private lemma q_preserves_weq (M : HomotopicalCat) {X Y : M.C.Obj} (f : M.C.Hom X Y) (hf : M.W f) :
    M.W (M.Q.map f) :=
  M.w_cancel_right (M.q_weq Y) ((M.q.natural f).symm ▸ M.w_comp (M.q_weq X) hf)

private lemma r_preserves_weq (N : HomotopicalCat) {X Y : N.C.Obj} (f : N.C.Hom X Y) (hf : N.W f) :
    N.W (N.R.map f) :=
  N.w_cancel_left (N.r_weq X) ((N.r.natural f) ▸ N.w_comp hf (N.r_weq Y))

private theorem part2 (M N : HomotopicalCat) (QA : QuillenAdj M N)
    (LM : Localization M) (LN : Localization N) :
    ∃ (LF : Functor LM.Ho LN.Ho) (RG : Functor LN.Ho LM.Ho)
      (_ : Adjunction LF RG),
      (IsLeftBousfield QA → IsFullyFaithful RG) ∧
      (IsRightBousfield QA → IsFullyFaithful LF) := by
  -- Define LF and RG via universal property of LM and LN
  let HF : Functor M.C LN.Ho := compFunctor M.Q (compFunctor QA.F LN.loc)
  have hHF : {X Y : M.C.Obj} → (f : M.C.Hom X Y) → M.W f → IsoInv LN.Ho (HF.map f) :=
    fun f hf => LN.inverts _ (QA.F_weq_cof (M.q_cof _) (M.q_cof _) (M.Q.map f) (q_preserves_weq M f hf))
  let LF : Functor LM.Ho LN.Ho := LM.lift HF hHF
  let HG : Functor N.C LM.Ho := compFunctor N.R (compFunctor QA.G LM.loc)
  have hHG : {X Y : N.C.Obj} → (f : N.C.Hom X Y) → N.W f → IsoInv LM.Ho (HG.map f) :=
    fun f hf => LM.inverts _ (QA.G_weq_fib (N.r_fib _) (N.r_fib _) (N.R.map f) (r_preserves_weq N f hf))
  let RG : Functor LN.Ho LM.Ho := LN.lift HG hHG
  have hLF_fac : compFunctor LM.loc LF = HF := LM.lift_fac HF hHF
  have hRG_fac : compFunctor LN.loc RG = HG := LN.lift_fac HG hHG
  -- Helper transport lemmas along hLF_fac and hRG_fac
  have hLF_obj : ∀ X, LF.obj (LM.loc.obj X) = LN.loc.obj (QA.F.obj (M.Q.obj X)) :=
    fun X => congrArg (fun K => K.obj X) hLF_fac
  have hRG_obj : ∀ Y, RG.obj (LN.loc.obj Y) = LM.loc.obj (QA.G.obj (N.R.obj Y)) :=
    fun Y => congrArg (fun K => K.obj Y) hRG_fac
  have hRGLF_obj : ∀ X, RG.obj (LF.obj (LM.loc.obj X)) =
      LM.loc.obj (QA.G.obj (N.R.obj (QA.F.obj (M.Q.obj X)))) := by
    intro X; rw [hLF_obj X, hRG_obj]
  have hLFRG_obj : ∀ Y, LF.obj (RG.obj (LN.loc.obj Y)) =
      LN.loc.obj (QA.F.obj (M.Q.obj (QA.G.obj (N.R.obj Y)))) := by
    intro Y; rw [hRG_obj Y, hLF_obj]
  -- Define unit η₀ : LM.loc ⇒ compFunctor LM.loc (compFunctor LF RG)
  -- Actually easier: generalize hLF_fac and hRG_fac? No, just use explicit transport!
  -- Wait: even cleaner: `compFunctor LM.loc (compFunctor LF RG) = compFunctor HF RG = compFunctor M.Q (compFunctor QA.F HG)`!
  have hcomp_RGLF : compFunctor LM.loc (compFunctor LF RG) =
      compFunctor M.Q (compFunctor QA.F (compFunctor N.R (compFunctor QA.G LM.loc))) := by
    change compFunctor (compFunctor LM.loc LF) RG = _
    rw [hLF_fac]
    change compFunctor M.Q (compFunctor QA.F (compFunctor LN.loc RG)) = _
    rw [hRG_fac]
  have hcomp_LFRG : compFunctor LN.loc (compFunctor RG LF) =
      compFunctor N.R (compFunctor QA.G (compFunctor M.Q (compFunctor QA.F LN.loc))) := by
    change compFunctor (compFunctor LN.loc RG) LF = _
    rw [hRG_fac]
    change compFunctor N.R (compFunctor QA.G (compFunctor LM.loc LF)) = _
    rw [hLF_fac]
  -- Natural transformation η_raw : LM.loc ⇒ compFunctor M.Q (compFunctor QA.F (compFunctor N.R (compFunctor QA.G LM.loc)))
  let η_raw : NatTrans (compFunctor LM.loc (idFunctor LM.Ho))
      (compFunctor M.Q (compFunctor QA.F (compFunctor N.R (compFunctor QA.G LM.loc)))) := {
    app := fun X =>
      LM.Ho.comp (LM.inverts (M.q.app X) (M.q_weq X)).inv
        (LM.loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj X)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X))))))
    natural := fun {X Y} f => by
      dsimp only [compFunctor, idFunctor]
      have hqinv : LM.Ho.comp (LM.loc.map f) (LM.inverts (M.q.app Y) (M.q_weq Y)).inv =
          LM.Ho.comp (LM.inverts (M.q.app X) (M.q_weq X)).inv (LM.loc.map (M.Q.map f)) := by
        have hnat : LM.Ho.comp (LM.loc.map (M.Q.map f)) (LM.loc.map (M.q.app Y)) =
            LM.Ho.comp (LM.loc.map (M.q.app X)) (LM.loc.map f) :=
          (LM.loc.map_comp _ _).symm.trans <| (congrArg LM.loc.map (M.q.natural f)).trans (LM.loc.map_comp _ _)
        exact (LM.Ho.id_comp _).symm.trans <|
          (congrArg (fun x => LM.Ho.comp x _) (LM.inverts (M.q.app X) (M.q_weq X)).inv_hom.symm).trans <|
          (LM.Ho.comp_assoc _ _ _).trans <|
          (congrArg (LM.Ho.comp _) ((LM.Ho.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun x => LM.Ho.comp x _) hnat.symm).trans <|
            (LM.Ho.comp_assoc _ _ _).trans <|
            (congrArg (LM.Ho.comp _) (LM.inverts (M.q.app Y) (M.q_weq Y)).hom_inv).trans (LM.Ho.comp_id _)))
      have hmid : M.C.comp (M.Q.map f)
          (M.C.comp (QA.adj.unit.app (M.Q.obj Y)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj Y))))) =
          M.C.comp (M.C.comp (QA.adj.unit.app (M.Q.obj X)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X)))))
            (QA.G.map (N.R.map (QA.F.map (M.Q.map f)))) :=
        (M.C.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => M.C.comp x _) (QA.adj.unit.natural (M.Q.map f))).trans <|
          (M.C.comp_assoc _ _ _).trans <|
          (congrArg (M.C.comp _) ((QA.G.map_comp _ _).symm.trans <|
            (congrArg QA.G.map (N.r.natural (QA.F.map (M.Q.map f)))).trans (QA.G.map_comp _ _))).trans <|
          (M.C.comp_assoc _ _ _).symm
      exact (LM.Ho.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun x => LM.Ho.comp x _) hqinv).trans <|
        (LM.Ho.comp_assoc _ _ _).trans <|
        (congrArg (LM.Ho.comp _) ((LM.loc.map_comp _ _).symm.trans <|
          (congrArg LM.loc.map hmid).trans (LM.loc.map_comp _ _))).trans <|
        (LM.Ho.comp_assoc _ _ _).symm
  }
  let η : NatTrans (idFunctor LM.Ho) (compFunctor LF RG) :=
    LM.liftNat (hcomp_RGLF.symm ▸ η_raw)
  -- Natural transformation ε_raw : compFunctor N.R (compFunctor QA.G (compFunctor M.Q (compFunctor QA.F LN.loc))) ⇒ LN.loc
  let ε_raw : NatTrans (compFunctor N.R (compFunctor QA.G (compFunctor M.Q (compFunctor QA.F LN.loc))))
      (compFunctor LN.loc (idFunctor LN.Ho)) := {
    app := fun Y =>
      LN.Ho.comp (LN.loc.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y)))) (QA.adj.counit.app (N.R.obj Y))))
        (LN.inverts (N.r.app Y) (N.r_weq Y)).inv
    natural := fun {X Y} f => by
      have hrinv : LN.Ho.comp (LN.inverts (N.r.app X) (N.r_weq X)).inv (LN.loc.map f) =
          LN.Ho.comp (LN.loc.map (N.R.map f)) (LN.inverts (N.r.app Y) (N.r_weq Y)).inv := by
        have hnat : LN.Ho.comp (LN.loc.map f) (LN.loc.map (N.r.app Y)) =
            LN.Ho.comp (LN.loc.map (N.r.app X)) (LN.loc.map (N.R.map f)) :=
          (LN.loc.map_comp _ _).symm.trans <| (congrArg LN.loc.map (N.r.natural f)).trans (LN.loc.map_comp _ _)
        exact (LN.Ho.comp_id _).symm.trans <|
          (congrArg (LN.Ho.comp _) (LN.inverts (N.r.app Y) (N.r_weq Y)).hom_inv.symm).trans <|
          (LN.Ho.comp_assoc _ _ _).trans <|
          (congrArg (LN.Ho.comp _) ((LN.Ho.comp_assoc _ _ _).symm.trans <|
            congrArg (fun x => LN.Ho.comp x _) hnat)).trans <|
          (LN.Ho.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => LN.Ho.comp x _) ((LN.Ho.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun x => LN.Ho.comp x _) (LN.inverts (N.r.app X) (N.r_weq X)).inv_hom).trans (LN.Ho.id_comp _)))
      have hmid : N.C.comp (QA.F.map (M.Q.map (QA.G.map (N.R.map f))))
          (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y)))) (QA.adj.counit.app (N.R.obj Y))) =
          N.C.comp (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj X)))) (QA.adj.counit.app (N.R.obj X)))
            (N.R.map f) :=
        (N.C.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => N.C.comp x _) ((QA.F.map_comp _ _).symm.trans <|
            (congrArg QA.F.map (M.q.natural (QA.G.map (N.R.map f)))).trans (QA.F.map_comp _ _))).trans <|
          (N.C.comp_assoc _ _ _).trans <|
          (congrArg (N.C.comp _) (QA.adj.counit.natural (N.R.map f))).trans <|
          (N.C.comp_assoc _ _ _).symm
      exact (LN.Ho.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun x => LN.Ho.comp x _) ((LN.loc.map_comp _ _).symm.trans <|
          (congrArg LN.loc.map hmid).trans (LN.loc.map_comp _ _))).trans <|
        (LN.Ho.comp_assoc _ _ _).trans <|
        (congrArg (LN.Ho.comp _) hrinv.symm).trans <|
        (LN.Ho.comp_assoc _ _ _).symm
  }
  let ε : NatTrans (compFunctor RG LF) (idFunctor LN.Ho) :=
    LN.liftNat (hcomp_LFRG.symm ▸ ε_raw)
  -- Now prove the two triangle identities using liftNat_uniq!
  have hleft_tri : ∀ Z : LM.Ho.Obj,
      LN.Ho.comp (LF.map (η.app Z)) (ε.app (LF.obj Z)) = LN.Ho.id (LF.obj Z) := by
    let α1 : NatTrans LF LF := {
      app := fun Z => LN.Ho.comp (LF.map (η.app Z)) (ε.app (LF.obj Z))
      natural := fun {Z1 Z2} f =>
        (LN.Ho.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => LN.Ho.comp x _) ((LF.map_comp _ _).symm.trans <|
            (congrArg LF.map (η.natural f)).trans (LF.map_comp _ _))).trans <|
          (LN.Ho.comp_assoc _ _ _).trans <|
          (congrArg (LN.Ho.comp _) (ε.natural (LF.map f))).trans <|
          (LN.Ho.comp_assoc _ _ _).symm
    }
    let α2 : NatTrans LF LF := {
      app := fun Z => LN.Ho.id (LF.obj Z)
      natural := fun f => by rw [LN.Ho.comp_id, LN.Ho.id_comp]
    }
    have heq : α1 = α2 := LM.liftNat_uniq α1 α2 (fun X => by
      dsimp only [α1, α2]
      have hηX : η.app (LM.loc.obj X) = (hcomp_RGLF.symm ▸ η_raw).app X := LM.liftNat_fac _ X
      rw [hηX]
      -- Generalize hLF_fac and hRG_fac? We can compute directly using hLF_fac, hRG_fac!
      -- Use a helper that eliminates hLF_fac and hRG_fac by `cases`!
      have hgen : ∀ (LF' : Functor LM.Ho LN.Ho) (RG' : Functor LN.Ho LM.Ho)
          (h1 : compFunctor LM.loc LF' = HF) (h2 : compFunctor LN.loc RG' = HG)
          (h12 : compFunctor LM.loc (compFunctor LF' RG') =
            compFunctor M.Q (compFunctor QA.F (compFunctor N.R (compFunctor QA.G LM.loc))))
          (h21 : compFunctor LN.loc (compFunctor RG' LF') =
            compFunctor N.R (compFunctor QA.G (compFunctor M.Q (compFunctor QA.F LN.loc)))),
          LN.Ho.comp (LF'.map ((h12.symm ▸ η_raw).app X))
            ((LN.liftNat (h21.symm ▸ ε_raw)).app (LF'.obj (LM.loc.obj X))) =
          LN.Ho.id (LF'.obj (LM.loc.obj X)) := by
        intro LF' RG' h1 h2 h12 h21
        -- Rewrite LF'.obj (LM.loc.obj X) using h1, and (LN.liftNat _).app (LN.loc.obj _) using LN.liftNat_fac!
        have hobj1 : LF'.obj (LM.loc.obj X) = LN.loc.obj (QA.F.obj (M.Q.obj X)) :=
          congrArg (fun K => K.obj X) h1
        have hε_app : (LN.liftNat (h21.symm ▸ ε_raw)).app (LN.loc.obj (QA.F.obj (M.Q.obj X))) =
            (h21.symm ▸ ε_raw).app (QA.F.obj (M.Q.obj X)) := LN.liftNat_fac _ _
        -- Transport along h1 and h2
        -- Notice: in fact, we can compute LF'.map on LM.loc.map f and LM.inverts!
        have hLF_map : ∀ {A B : M.C.Obj} (f : M.C.Hom A B),
            LF'.map (LM.loc.map f) =
              (congrArg (fun K => K.obj A) h1).symm ▸ (congrArg (fun K => K.obj B) h1).symm ▸
                LN.loc.map (QA.F.map (M.Q.map f)) := by
          intro A B f
          have hfeq : ∀ {K1 K2 : Functor M.C LN.Ho} (heq : K1 = K2) {A B : M.C.Obj} (f : M.C.Hom A B),
              K1.map f = (congrArg (fun K => K.obj A) heq).symm ▸ (congrArg (fun K => K.obj B) heq).symm ▸ K2.map f := by
            intro K1 K2 heq A B f; cases heq; rfl
          exact hfeq h1 f
        -- Prove LN.loc.map (F (Q (q X))) = LN.loc.map (F (q (Q X)))!
        have hFq_eq : LN.loc.map (QA.F.map (M.Q.map (M.q.app X))) =
            LN.loc.map (QA.F.map (M.q.app (M.Q.obj X))) := by
          have h1 : M.C.comp (M.Q.map (M.q.app X)) (M.q.app X) =
              M.C.comp (M.q.app (M.Q.obj X)) (M.q.app X) := M.q.natural (M.q.app X)
          have h2 : M.C.comp (M.Q.map (M.Q.map (M.q.app X))) (M.Q.map (M.q.app X)) =
              M.C.comp (M.Q.map (M.q.app (M.Q.obj X))) (M.Q.map (M.q.app X)) :=
            (M.Q.map_comp _ _).symm.trans <| (congrArg M.Q.map h1).trans (M.Q.map_comp _ _)
          have h3 : LN.Ho.comp (LN.loc.map (QA.F.map (M.Q.map (M.Q.map (M.q.app X)))))
              (LN.loc.map (QA.F.map (M.Q.map (M.q.app X)))) =
              LN.Ho.comp (LN.loc.map (QA.F.map (M.Q.map (M.q.app (M.Q.obj X)))))
              (LN.loc.map (QA.F.map (M.Q.map (M.q.app X)))) :=
            (LN.loc.map_comp _ _).symm.trans <|
              (congrArg LN.loc.map ((QA.F.map_comp _ _).symm.trans <|
                (congrArg QA.F.map h2).trans (QA.F.map_comp _ _))).trans (LN.loc.map_comp _ _)
          have hiso1 := LN.inverts _ (QA.F_weq_cof (M.q_cof _) (M.q_cof _) (M.Q.map (M.q.app X))
            (q_preserves_weq M (M.q.app X) (M.q_weq X)))
          have h4 : LN.loc.map (QA.F.map (M.Q.map (M.Q.map (M.q.app X)))) =
              LN.loc.map (QA.F.map (M.Q.map (M.q.app (M.Q.obj X)))) :=
            (LN.Ho.comp_id _).symm.trans <|
              (congrArg (LN.Ho.comp _) hiso1.hom_inv.symm).trans <|
              (LN.Ho.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun x => LN.Ho.comp x _) h3).trans <|
              (LN.Ho.comp_assoc _ _ _).trans <|
              (congrArg (LN.Ho.comp _) hiso1.hom_inv).trans (LN.Ho.comp_id _)
          have hnat1 : M.C.comp (M.Q.map (M.Q.map (M.q.app X))) (M.q.app (M.Q.obj X)) =
              M.C.comp (M.q.app (M.Q.obj (M.Q.obj X))) (M.Q.map (M.q.app X)) :=
            M.q.natural (M.Q.map (M.q.app X))
          have hnat2 : M.C.comp (M.Q.map (M.q.app (M.Q.obj X))) (M.q.app (M.Q.obj X)) =
              M.C.comp (M.q.app (M.Q.obj (M.Q.obj X))) (M.q.app (M.Q.obj X)) :=
            M.q.natural (M.q.app (M.Q.obj X))
          have h5 : LN.Ho.comp (LN.loc.map (QA.F.map (M.q.app (M.Q.obj (M.Q.obj X)))))
              (LN.loc.map (QA.F.map (M.Q.map (M.q.app X)))) =
              LN.Ho.comp (LN.loc.map (QA.F.map (M.q.app (M.Q.obj (M.Q.obj X)))))
              (LN.loc.map (QA.F.map (M.q.app (M.Q.obj X)))) :=
            (LN.loc.map_comp _ _).symm.trans <|
              (congrArg LN.loc.map ((QA.F.map_comp _ _).symm.trans <|
                (congrArg QA.F.map hnat1.symm).trans (QA.F.map_comp _ _))).trans <|
              (LN.loc.map_comp _ _).trans <|
              (congrArg (fun x => LN.Ho.comp x _) h4).trans <|
              (LN.loc.map_comp _ _).symm.trans <|
              (congrArg LN.loc.map ((QA.F.map_comp _ _).symm.trans <|
                (congrArg QA.F.map hnat2).trans (QA.F.map_comp _ _))).trans <|
              LN.loc.map_comp _ _
          have hiso2 := LN.inverts _ (QA.F_weq_cof (M.q_cof _) (M.q_cof _) (M.q.app (M.Q.obj (M.Q.obj X)))
            (M.q_weq _))
          exact (LN.Ho.id_comp _).symm.trans <|
            (congrArg (fun x => LN.Ho.comp x _) hiso2.inv_hom.symm).trans <|
            (LN.Ho.comp_assoc _ _ _).trans <|
            (congrArg (LN.Ho.comp _) h5).trans <|
            (LN.Ho.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun x => LN.Ho.comp x _) hiso2.inv_hom).trans (LN.Ho.id_comp _)
        -- Main chase in LN.Ho
        have hchase : N.C.comp
            (QA.F.map (M.Q.map (M.C.comp (QA.adj.unit.app (M.Q.obj X)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X)))))))
            (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj (QA.F.obj (M.Q.obj X))))))
              (QA.adj.counit.app (N.R.obj (QA.F.obj (M.Q.obj X))))) =
            N.C.comp (QA.F.map (M.q.app (M.Q.obj X))) (N.r.app (QA.F.obj (M.Q.obj X))) :=
          (N.C.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun x => N.C.comp x _) ((QA.F.map_comp _ _).symm.trans <|
              (congrArg QA.F.map (M.q.natural (M.C.comp (QA.adj.unit.app (M.Q.obj X))
                (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X))))))).trans <|
              (QA.F.map_comp _ _).trans <|
              congrArg (N.C.comp _) (QA.F.map_comp _ _))).trans <|
            (N.C.comp_assoc _ _ _).trans <|
            (congrArg (N.C.comp _) ((N.C.comp_assoc _ _ _).trans <|
              (congrArg (N.C.comp _) (QA.adj.counit.natural (N.r.app (QA.F.obj (M.Q.obj X))))).trans <|
              (N.C.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun x => N.C.comp x _) (QA.adj.left_triangle (M.Q.obj X))).trans (N.C.id_comp _)))
        have hnat_cast : ∀ {C1 D1 : Cat} {K1 K2 L1 L2 : Functor C1 D1}
            (hK : K1 = K2) (hL : L1 = L2) (α : NatTrans K1 L1) (A : C1.Obj),
            (hK ▸ hL ▸ α : NatTrans K2 L2).app A =
              (congrArg (fun F => F.obj A) hK) ▸ (congrArg (fun F => F.obj A) hL) ▸ α.app A := by
          intro _ _ _ _ _ _ hK hL α A; cases hK; cases hL; rfl
        have hε_eq : (LN.liftNat (h21.symm ▸ ε_raw)).app (LF'.obj (LM.loc.obj X)) =
            hobj1.symm ▸ (congrArg (fun K => K.obj (QA.F.obj (M.Q.obj X))) h21).symm ▸
              ε_raw.app (QA.F.obj (M.Q.obj X)) := by
          have htmp : ∀ (Z : LN.Ho.Obj) (hz : Z = LN.loc.obj (QA.F.obj (M.Q.obj X))),
              (LN.liftNat (h21.symm ▸ ε_raw)).app Z =
                hz.symm ▸ (congrArg (fun K => K.obj (QA.F.obj (M.Q.obj X))) h21).symm ▸
                  ε_raw.app (QA.F.obj (M.Q.obj X)) := by
            intro Z hz; subst hz
            rw [LN.liftNat_fac]
            exact hnat_cast h21.symm rfl ε_raw (QA.F.obj (M.Q.obj X))
          exact htmp (LF'.obj (LM.loc.obj X)) hobj1
        have hiso_q : IsoInv LN.Ho (LF'.map (LM.loc.map (M.q.app X))) := {
          inv := LF'.map (LM.inverts (M.q.app X) (M.q_weq X)).inv
          hom_inv := by rw [← LF'.map_comp, (LM.inverts (M.q.app X) (M.q_weq X)).hom_inv, LF'.map_id]
          inv_hom := by rw [← LF'.map_comp, (LM.inverts (M.q.app X) (M.q_weq X)).inv_hom, LF'.map_id]
        }
        have hpre : LN.Ho.comp (LF'.map (LM.loc.map (M.q.app X)))
            (LN.Ho.comp (LF'.map ((h12.symm ▸ η_raw).app X))
              ((LN.liftNat (h21.symm ▸ ε_raw)).app (LF'.obj (LM.loc.obj X)))) =
            LN.Ho.comp (LF'.map (LM.loc.map (M.q.app X))) (LN.Ho.id (LF'.obj (LM.loc.obj X))) := by
          refine (LN.Ho.comp_assoc _ _ _).symm.trans (Eq.trans ?_ (LN.Ho.comp_id _).symm)
          have hη_simp : LM.Ho.comp (LM.loc.map (M.q.app X)) ((h12.symm ▸ η_raw).app X) =
              (congrArg (fun K => K.obj X) h12).symm ▸
                LM.loc.map (M.C.comp (QA.adj.unit.app (M.Q.obj X)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X))))) := by
            have hc1 := hnat_cast rfl h12.symm η_raw X
            dsimp only at hc1
            rw [hc1]
            have hcomp_cast : ∀ {A B C1 C2 : LM.Ho.Obj} (heq : C1 = C2) (u : LM.Ho.Hom A B) (v : LM.Ho.Hom B C1),
                LM.Ho.comp u (heq ▸ v) = heq ▸ LM.Ho.comp u v := by intro _ _ _ _ heq _ _; cases heq; rfl
            refine (hcomp_cast _ _ _).trans ?_
            congr 1
            exact (LM.Ho.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun x => LM.Ho.comp x _) (LM.inverts (M.q.app X) (M.q_weq X)).hom_inv).trans (LM.Ho.id_comp _)
          have hmc : LN.Ho.comp (LF'.map (LM.loc.map (M.q.app X))) (LF'.map ((h12.symm ▸ η_raw).app X)) =
              LF'.map (LM.Ho.comp (LM.loc.map (M.q.app X)) ((h12.symm ▸ η_raw).app X)) :=
            (LF'.map_comp _ _).symm
          refine (congrArg (fun x => LN.Ho.comp x _) (hmc.trans (congrArg LF'.map hη_simp))).trans ?_
          rw [hε_eq]
          have hmap_cast : ∀ {A B1 B2 : LM.Ho.Obj} (heq : B1 = B2) (u : LM.Ho.Hom A B1),
              LF'.map (heq ▸ u) = (congrArg LF'.obj heq) ▸ LF'.map u := by
            intro _ _ _ heq _; cases heq; rfl
          refine (congrArg (fun x => LN.Ho.comp x _) (hmap_cast _ _)).trans ?_
          have hlf1 := hLF_map (M.C.comp (QA.adj.unit.app (M.Q.obj X)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X)))))
          have hlf2 := hLF_map (M.q.app X)
          have hcongr_comp : ∀ {A B C : LN.Ho.Obj} {u1 u2 : LN.Ho.Hom A B} (v : LN.Ho.Hom B C),
              u1 = u2 → LN.Ho.comp u1 v = LN.Ho.comp u2 v := by intro _ _ _ _ _ v h; exact congrArg (fun x => LN.Ho.comp x v) h
          have hcongr_cast : ∀ {A B1 B2 : LN.Ho.Obj} (heq : B1 = B2) {u1 u2 : LN.Ho.Hom A B1},
              u1 = u2 → (heq ▸ u1 : LN.Ho.Hom A B2) = heq ▸ u2 := by intro _ _ _ heq _ _ h; cases heq; exact h
          refine (hcongr_comp _ (hcongr_cast _ hlf1)).trans (Eq.trans ?_ hlf2.symm)
          have hcore : LN.Ho.comp
              (LN.loc.map (QA.F.map (M.Q.map (M.C.comp (QA.adj.unit.app (M.Q.obj X))
                (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X))))))))
              (ε_raw.app (QA.F.obj (M.Q.obj X))) =
              LN.loc.map (QA.F.map (M.Q.map (M.q.app X))) :=
            (LN.Ho.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun x => LN.Ho.comp x _) ((LN.loc.map_comp _ _).symm.trans <|
                (congrArg LN.loc.map hchase).trans (LN.loc.map_comp _ _))).trans <|
              (LN.Ho.comp_assoc _ _ _).trans <|
              (congrArg (LN.Ho.comp _) (LN.inverts (N.r.app (QA.F.obj (M.Q.obj X))) (N.r_weq _)).hom_inv).trans <|
              (LN.Ho.comp_id _).trans hFq_eq.symm
          have hcollapse : ∀ (F : LN.Ho.Obj → LN.Ho.Obj) {A1 A2 B2 B3 C1 C2 : LN.Ho.Obj}
              (hA : A2 = A1) (hA' : A2 = A1) (hB1 : B2 = F C1) (hB2 : B3 = B2) (hB : B3 = F C2)
              (hC : C2 = C1) (hC' : C2 = C1)
              (u : LN.Ho.Hom A2 B3) (v : LN.Ho.Hom B3 C2) (w : LN.Ho.Hom A2 C2),
              LN.Ho.comp u v = w →
              LN.Ho.comp ((hB1 ▸ (hA ▸ (hB2 ▸ u))) : LN.Ho.Hom A1 (F C1))
                ((hC ▸ (hB ▸ v : LN.Ho.Hom (F C2) C2)) : LN.Ho.Hom (F C1) C1) =
              (hA' ▸ (hC' ▸ w) : LN.Ho.Hom A1 C1) := by
            intro F _ _ _ _ _ _ hA hA' hB1 hB2 hB hC hC' u v w h
            cases hA; cases hC; cases hB1; cases hB2; exact h
          exact hcollapse (fun Z => LF'.obj (RG'.obj Z)) _ _ _ _ _ _ _ _ _ _ hcore
        exact (LN.Ho.id_comp _).symm.trans <|
          (congrArg (fun x => LN.Ho.comp x _) hiso_q.inv_hom.symm).trans <|
          (LN.Ho.comp_assoc _ _ _).trans <|
          (congrArg (LN.Ho.comp _) hpre).trans <|
          (LN.Ho.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => LN.Ho.comp x _) hiso_q.inv_hom).trans (LN.Ho.id_comp _)
      exact hgen LF RG hLF_fac hRG_fac hcomp_RGLF hcomp_LFRG)
    intro Z
    exact congrArg (fun α => α.app Z) heq
  -- Dual right triangle identity
  have hright_tri : ∀ W : LN.Ho.Obj,
      LM.Ho.comp (η.app (RG.obj W)) (RG.map (ε.app W)) = LM.Ho.id (RG.obj W) := by
    let β1 : NatTrans RG RG := {
      app := fun W => LM.Ho.comp (η.app (RG.obj W)) (RG.map (ε.app W))
      natural := fun {W1 W2} f =>
        (LM.Ho.comp_assoc _ _ _).symm.trans <|
          (congrArg (fun x => LM.Ho.comp x _) (η.natural (RG.map f))).trans <|
          (LM.Ho.comp_assoc _ _ _).trans <|
          (congrArg (LM.Ho.comp _) ((RG.map_comp _ _).symm.trans <|
            (congrArg RG.map (ε.natural f)).trans (RG.map_comp _ _))).trans <|
          (LM.Ho.comp_assoc _ _ _).symm
    }
    let β2 : NatTrans RG RG := {
      app := fun W => LM.Ho.id (RG.obj W)
      natural := fun f => by rw [LM.Ho.comp_id, LM.Ho.id_comp]
    }
    have heq : β1 = β2 := LN.liftNat_uniq β1 β2 (fun Y => by
      dsimp only [β1, β2]
      have hεY : ε.app (LN.loc.obj Y) = (hcomp_LFRG.symm ▸ ε_raw).app Y := LN.liftNat_fac _ Y
      rw [hεY]
      have hgen : ∀ (LF' : Functor LM.Ho LN.Ho) (RG' : Functor LN.Ho LM.Ho)
          (h1 : compFunctor LM.loc LF' = HF) (h2 : compFunctor LN.loc RG' = HG)
          (h12 : compFunctor LM.loc (compFunctor LF' RG') =
            compFunctor M.Q (compFunctor QA.F (compFunctor N.R (compFunctor QA.G LM.loc))))
          (h21 : compFunctor LN.loc (compFunctor RG' LF') =
            compFunctor N.R (compFunctor QA.G (compFunctor M.Q (compFunctor QA.F LN.loc)))),
          LM.Ho.comp ((LM.liftNat (h12.symm ▸ η_raw)).app (RG'.obj (LN.loc.obj Y)))
            (RG'.map ((h21.symm ▸ ε_raw).app Y)) =
          LM.Ho.id (RG'.obj (LN.loc.obj Y)) := by
        intro LF' RG' h1 h2 h12 h21
        have hobj2 : RG'.obj (LN.loc.obj Y) = LM.loc.obj (QA.G.obj (N.R.obj Y)) :=
          congrArg (fun K => K.obj Y) h2
        have hRG_map : ∀ {A B : N.C.Obj} (f : N.C.Hom A B),
            RG'.map (LN.loc.map f) =
              (congrArg (fun K => K.obj A) h2).symm ▸ (congrArg (fun K => K.obj B) h2).symm ▸
                LM.loc.map (QA.G.map (N.R.map f)) := by
          intro A B f
          have hfeq : ∀ {K1 K2 : Functor N.C LM.Ho} (heq : K1 = K2) {A B : N.C.Obj} (f : N.C.Hom A B),
              K1.map f = (congrArg (fun K => K.obj A) heq).symm ▸ (congrArg (fun K => K.obj B) heq).symm ▸ K2.map f := by
            intro K1 K2 heq A B f; cases heq; rfl
          exact hfeq h2 f
        have hGr_eq : LM.loc.map (QA.G.map (N.R.map (N.r.app Y))) =
            LM.loc.map (QA.G.map (N.r.app (N.R.obj Y))) := by
          have h1 : N.C.comp (N.r.app Y) (N.r.app (N.R.obj Y)) =
              N.C.comp (N.r.app Y) (N.R.map (N.r.app Y)) := N.r.natural (N.r.app Y)
          have h2 : N.C.comp (N.R.map (N.r.app Y)) (N.R.map (N.r.app (N.R.obj Y))) =
              N.C.comp (N.R.map (N.r.app Y)) (N.R.map (N.R.map (N.r.app Y))) :=
            (N.R.map_comp _ _).symm.trans <| (congrArg N.R.map h1).trans (N.R.map_comp _ _)
          have h3 : LM.Ho.comp (LM.loc.map (QA.G.map (N.R.map (N.r.app Y))))
              (LM.loc.map (QA.G.map (N.R.map (N.r.app (N.R.obj Y))))) =
              LM.Ho.comp (LM.loc.map (QA.G.map (N.R.map (N.r.app Y))))
              (LM.loc.map (QA.G.map (N.R.map (N.R.map (N.r.app Y))))) :=
            (LM.loc.map_comp _ _).symm.trans <|
              (congrArg LM.loc.map ((QA.G.map_comp _ _).symm.trans <|
                (congrArg QA.G.map h2).trans (QA.G.map_comp _ _))).trans (LM.loc.map_comp _ _)
          have hiso1 := LM.inverts _ (QA.G_weq_fib (N.r_fib _) (N.r_fib _) (N.R.map (N.r.app Y))
            (r_preserves_weq N (N.r.app Y) (N.r_weq Y)))
          have h4 : LM.loc.map (QA.G.map (N.R.map (N.r.app (N.R.obj Y)))) =
              LM.loc.map (QA.G.map (N.R.map (N.R.map (N.r.app Y)))) :=
            (LM.Ho.id_comp _).symm.trans <|
              (congrArg (fun x => LM.Ho.comp x _) hiso1.inv_hom.symm).trans <|
              (LM.Ho.comp_assoc _ _ _).trans <|
              (congrArg (LM.Ho.comp _) h3).trans <|
              (LM.Ho.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun x => LM.Ho.comp x _) hiso1.inv_hom).trans (LM.Ho.id_comp _)
          have hnat1 : N.C.comp (N.R.map (N.r.app Y)) (N.r.app (N.R.obj (N.R.obj Y))) =
              N.C.comp (N.r.app (N.R.obj Y)) (N.R.map (N.R.map (N.r.app Y))) :=
            N.r.natural (N.R.map (N.r.app Y))
          have hnat2 : N.C.comp (N.r.app (N.R.obj Y)) (N.r.app (N.R.obj (N.R.obj Y))) =
              N.C.comp (N.r.app (N.R.obj Y)) (N.R.map (N.r.app (N.R.obj Y))) :=
            N.r.natural (N.r.app (N.R.obj Y))
          have h5 : LM.Ho.comp (LM.loc.map (QA.G.map (N.R.map (N.r.app Y))))
              (LM.loc.map (QA.G.map (N.r.app (N.R.obj (N.R.obj Y))))) =
              LM.Ho.comp (LM.loc.map (QA.G.map (N.r.app (N.R.obj Y))))
              (LM.loc.map (QA.G.map (N.r.app (N.R.obj (N.R.obj Y))))) :=
            (LM.loc.map_comp _ _).symm.trans <|
              (congrArg LM.loc.map ((QA.G.map_comp _ _).symm.trans <|
                (congrArg QA.G.map hnat1).trans (QA.G.map_comp _ _))).trans <|
              (LM.loc.map_comp _ _).trans <|
              (congrArg (LM.Ho.comp _) h4.symm).trans <|
              (LM.loc.map_comp _ _).symm.trans <|
              (congrArg LM.loc.map ((QA.G.map_comp _ _).symm.trans <|
                (congrArg QA.G.map hnat2.symm).trans (QA.G.map_comp _ _))).trans <|
              LM.loc.map_comp _ _
          have hiso2 := LM.inverts _ (QA.G_weq_fib (N.r_fib _) (N.r_fib _) (N.r.app (N.R.obj (N.R.obj Y)))
            (N.r_weq _))
          exact (LM.Ho.comp_id _).symm.trans <|
            (congrArg (LM.Ho.comp _) hiso2.hom_inv.symm).trans <|
            (LM.Ho.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun x => LM.Ho.comp x _) h5).trans <|
            (LM.Ho.comp_assoc _ _ _).trans <|
            (congrArg (LM.Ho.comp _) hiso2.hom_inv).trans (LM.Ho.comp_id _)
        have hchase : M.C.comp
            (M.C.comp (QA.adj.unit.app (M.Q.obj (QA.G.obj (N.R.obj Y))))
              (QA.G.map (N.r.app (QA.F.obj (M.Q.obj (QA.G.obj (N.R.obj Y)))))))
            (QA.G.map (N.R.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
              (QA.adj.counit.app (N.R.obj Y))))) =
            M.C.comp (M.q.app (QA.G.obj (N.R.obj Y))) (QA.G.map (N.r.app (N.R.obj Y))) :=
          (M.C.comp_assoc _ _ _).trans <|
            (congrArg (M.C.comp _) ((QA.G.map_comp _ _).symm.trans <|
              (congrArg QA.G.map (N.r.natural (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
                (QA.adj.counit.app (N.R.obj Y)))).symm).trans <|
              (QA.G.map_comp _ _).trans <|
              congrArg (fun x => M.C.comp x _) (QA.G.map_comp _ _))).trans <|
            (M.C.comp_assoc _ _ _).symm.trans <|
            (congrArg (fun x => M.C.comp x _) ((M.C.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun x => M.C.comp x _) (QA.adj.unit.natural (M.q.app (QA.G.obj (N.R.obj Y)))).symm).trans <|
              (M.C.comp_assoc _ _ _).trans <|
              (congrArg (M.C.comp _) (QA.adj.right_triangle (N.R.obj Y))).trans (M.C.comp_id _)))
        have hnat_cast : ∀ {C1 D1 : Cat} {K1 K2 L1 L2 : Functor C1 D1}
            (hK : K1 = K2) (hL : L1 = L2) (α : NatTrans K1 L1) (A : C1.Obj),
            (hK ▸ hL ▸ α : NatTrans K2 L2).app A =
              (congrArg (fun F => F.obj A) hK) ▸ (congrArg (fun F => F.obj A) hL) ▸ α.app A := by
          intro _ _ _ _ _ _ hK hL α A; cases hK; cases hL; rfl
        have hη_eq : (LM.liftNat (h12.symm ▸ η_raw)).app (RG'.obj (LN.loc.obj Y)) =
            hobj2.symm ▸ (congrArg (fun K => K.obj (QA.G.obj (N.R.obj Y))) h12).symm ▸
              η_raw.app (QA.G.obj (N.R.obj Y)) := by
          have htmp : ∀ (Z : LM.Ho.Obj) (hz : Z = LM.loc.obj (QA.G.obj (N.R.obj Y))),
              (LM.liftNat (h12.symm ▸ η_raw)).app Z =
                hz.symm ▸ (congrArg (fun K => K.obj (QA.G.obj (N.R.obj Y))) h12).symm ▸
                  η_raw.app (QA.G.obj (N.R.obj Y)) := by
            intro Z hz; subst hz
            rw [LM.liftNat_fac]
            exact hnat_cast rfl h12.symm η_raw (QA.G.obj (N.R.obj Y))
          exact htmp (RG'.obj (LN.loc.obj Y)) hobj2
        have hiso_r : IsoInv LM.Ho (RG'.map (LN.loc.map (N.r.app Y))) := {
          inv := RG'.map (LN.inverts (N.r.app Y) (N.r_weq Y)).inv
          hom_inv := by rw [← RG'.map_comp, (LN.inverts (N.r.app Y) (N.r_weq Y)).hom_inv, RG'.map_id]
          inv_hom := by rw [← RG'.map_comp, (LN.inverts (N.r.app Y) (N.r_weq Y)).inv_hom, RG'.map_id]
        }
        have hpost : LM.Ho.comp
            (LM.Ho.comp ((LM.liftNat (h12.symm ▸ η_raw)).app (RG'.obj (LN.loc.obj Y)))
              (RG'.map ((h21.symm ▸ ε_raw).app Y)))
            (RG'.map (LN.loc.map (N.r.app Y))) =
            LM.Ho.comp (LM.Ho.id (RG'.obj (LN.loc.obj Y))) (RG'.map (LN.loc.map (N.r.app Y))) := by
          rw [LM.Ho.id_comp]
          have hε_simp : LN.Ho.comp ((h21.symm ▸ ε_raw).app Y) (LN.loc.map (N.r.app Y)) =
              (congrArg (fun K => K.obj Y) h21).symm ▸
                LN.loc.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y)))) (QA.adj.counit.app (N.R.obj Y))) := by
            have hc1 := hnat_cast h21.symm rfl ε_raw Y
            dsimp only at hc1
            rw [hc1]
            have hcomp_cast : ∀ {A1 A2 B C : LN.Ho.Obj} (heq : A1 = A2) (u : LN.Ho.Hom A1 B) (v : LN.Ho.Hom B C),
                LN.Ho.comp (heq ▸ u) v = heq ▸ LN.Ho.comp u v := by intro _ _ _ _ heq _ _; cases heq; rfl
            refine (hcomp_cast _ _ _).trans ?_
            congr 1
            exact (LN.Ho.comp_assoc _ _ _).trans <|
              (congrArg (LN.Ho.comp _) (LN.inverts (N.r.app Y) (N.r_weq Y)).inv_hom).trans (LN.Ho.comp_id _)
          refine (LM.Ho.comp_assoc _ _ _).trans ?_
          have hmc : LM.Ho.comp (RG'.map ((h21.symm ▸ ε_raw).app Y)) (RG'.map (LN.loc.map (N.r.app Y))) =
              RG'.map (LN.Ho.comp ((h21.symm ▸ ε_raw).app Y) (LN.loc.map (N.r.app Y))) :=
            (RG'.map_comp _ _).symm
          refine (congrArg (LM.Ho.comp _) (hmc.trans (congrArg RG'.map hε_simp))).trans ?_
          rw [hη_eq]
          have hmap_cast : ∀ {A1 A2 B : LN.Ho.Obj} (heq : A1 = A2) (u : LN.Ho.Hom A1 B),
              RG'.map (heq ▸ u) = (congrArg RG'.obj heq) ▸ RG'.map u := by
            intro _ _ _ heq _; cases heq; rfl
          refine (congrArg (LM.Ho.comp _) (hmap_cast _ _)).trans ?_
          have hrg1 := hRG_map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y)))) (QA.adj.counit.app (N.R.obj Y)))
          have hrg2 := hRG_map (N.r.app Y)
          have hcongr_comp : ∀ {A B C : LM.Ho.Obj} (u : LM.Ho.Hom A B) {v1 v2 : LM.Ho.Hom B C},
              v1 = v2 → LM.Ho.comp u v1 = LM.Ho.comp u v2 := by intro _ _ _ u _ _ h; exact congrArg _ h
          have hcongr_cast : ∀ {A1 A2 B : LM.Ho.Obj} (heq : A1 = A2) {u1 u2 : LM.Ho.Hom A1 B},
              u1 = u2 → (heq ▸ u1 : LM.Ho.Hom A2 B) = heq ▸ u2 := by intro _ _ _ heq _ _ h; cases heq; exact h
          refine (hcongr_comp _ (hcongr_cast _ hrg1)).trans (Eq.trans ?_ hrg2.symm)
          have hcore : LM.Ho.comp (η_raw.app (QA.G.obj (N.R.obj Y)))
              (LM.loc.map (QA.G.map (N.R.map (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y))))
                (QA.adj.counit.app (N.R.obj Y)))))) =
              LM.loc.map (QA.G.map (N.R.map (N.r.app Y))) :=
            (LM.Ho.comp_assoc _ _ _).trans <|
              (congrArg (LM.Ho.comp _) ((LM.loc.map_comp _ _).symm.trans <|
                (congrArg LM.loc.map hchase).trans (LM.loc.map_comp _ _))).trans <|
              (LM.Ho.comp_assoc _ _ _).symm.trans <|
              (congrArg (fun x => LM.Ho.comp x _)
                (LM.inverts (M.q.app (QA.G.obj (N.R.obj Y))) (M.q_weq _)).inv_hom).trans <|
              (LM.Ho.id_comp _).trans hGr_eq.symm
          have hcollapse : ∀ (F : LM.Ho.Obj → LM.Ho.Obj) {A1 A2 B2 B3 C1 C2 : LM.Ho.Obj}
              (hA : A2 = A1) (hA' : A2 = A1) (hB : B3 = F A2) (hB1 : B2 = F A1) (hB2 : B3 = B2)
              (hC : C2 = C1) (hC' : C2 = C1)
              (u : LM.Ho.Hom A2 B3) (v : LM.Ho.Hom B3 C2) (w : LM.Ho.Hom A2 C2),
              LM.Ho.comp u v = w →
              LM.Ho.comp ((hA ▸ (hB ▸ u : LM.Ho.Hom A2 (F A2))) : LM.Ho.Hom A1 (F A1))
                ((hB1 ▸ (hB2 ▸ (hC ▸ v))) : LM.Ho.Hom (F A1) C1) =
              (hA' ▸ (hC' ▸ w) : LM.Ho.Hom A1 C1) := by
            intro F _ _ _ _ _ _ hA hA' hB hB1 hB2 hC hC' u v w h
            cases hA; cases hB1; cases hB2; cases hC; exact h
          exact hcollapse (fun Z => RG'.obj (LF'.obj Z)) _ _ _ _ _ _ _ _ _ _ hcore
        calc LM.Ho.comp ((LM.liftNat (h12.symm ▸ η_raw)).app (RG'.obj (LN.loc.obj Y)))
              (RG'.map ((h21.symm ▸ ε_raw).app Y))
            = LM.Ho.comp _ (LM.Ho.id _) := (LM.Ho.comp_id _).symm
          _ = LM.Ho.comp _ (LM.Ho.comp (RG'.map (LN.loc.map (N.r.app Y))) hiso_r.inv) := by rw [hiso_r.hom_inv]
          _ = LM.Ho.comp (LM.Ho.comp _ (RG'.map (LN.loc.map (N.r.app Y)))) hiso_r.inv := (LM.Ho.comp_assoc _ _ _).symm
          _ = LM.Ho.comp (LM.Ho.comp (LM.Ho.id (RG'.obj (LN.loc.obj Y))) (RG'.map (LN.loc.map (N.r.app Y)))) hiso_r.inv := by
                exact congrArg (fun x => LM.Ho.comp x hiso_r.inv) hpost
          _ = LM.Ho.comp (LM.Ho.id (RG'.obj (LN.loc.obj Y))) (LM.Ho.comp (RG'.map (LN.loc.map (N.r.app Y))) hiso_r.inv) := LM.Ho.comp_assoc _ _ _
          _ = LM.Ho.id (RG'.obj (LN.loc.obj Y)) := (LM.Ho.id_comp _).trans hiso_r.hom_inv
      exact hgen LF RG hLF_fac hRG_fac hcomp_RGLF hcomp_LFRG)
    intro W
    exact congrArg (fun β => β.app W) heq
  let A : Adjunction LF RG := {
    unit := η
    counit := ε
    left_triangle := hleft_tri
    right_triangle := hright_tri
  }
  refine ⟨LF, RG, A, ?_, ?_⟩
  · intro hLB
    rw [(part1 A).1]
    intro Z
    obtain ⟨Y, ⟨isoY⟩⟩ := LN.ess_surj Z
    have hεY : IsIso LN.Ho (ε.app (LN.loc.obj Y)) := by
      have hfac := LN.liftNat_fac (hcomp_LFRG.symm ▸ ε_raw) Y
      dsimp only [ε]
      rw [hfac]
      have hweq : N.W (N.C.comp (QA.F.map (M.q.app (QA.G.obj (N.R.obj Y)))) (QA.adj.counit.app (N.R.obj Y))) :=
        hLB (N.R.obj Y) (N.r_fib Y)
      have hiso_raw : IsIso LN.Ho (ε_raw.app Y) :=
        isIso_comp LN.Ho (isIso_of_isoInv LN.Ho (LN.inverts _ hweq))
          (isIso_inv LN.Ho (LN.inverts (N.r.app Y) (N.r_weq Y)))
      have hcast_iso : ∀ {K1 K2 : Functor N.C LN.Ho} (heq : K1 = K2)
          (α : NatTrans K1 (compFunctor LN.loc (idFunctor LN.Ho))),
          IsIso LN.Ho (α.app Y) → IsIso LN.Ho ((heq ▸ α : NatTrans K2 _).app Y) := by
        intro _ _ heq _ h; cases heq; exact h
      exact hcast_iso hcomp_LFRG.symm ε_raw hiso_raw
    have hnat := ε.natural isoY.hom
    dsimp only [idFunctor, compFunctor] at hnat
    have hinv_hom : IsIso LN.Ho (LF.map (RG.map isoY.inv)) :=
      ⟨LF.map (RG.map isoY.hom),
       by rw [← LF.map_comp, ← RG.map_comp, isoY.inv_hom, RG.map_id, LF.map_id],
       by rw [← LF.map_comp, ← RG.map_comp, isoY.hom_inv, RG.map_id, LF.map_id]⟩
    have hεZ : ε.app Z = LN.Ho.comp (LF.map (RG.map isoY.inv)) (LN.Ho.comp (ε.app (LN.loc.obj Y)) isoY.hom) := by
      dsimp only [idFunctor, compFunctor]
      rw [← hnat, ← LN.Ho.comp_assoc, ← LF.map_comp, ← RG.map_comp, isoY.inv_hom, RG.map_id, LF.map_id, LN.Ho.id_comp]
    rw [hεZ]
    exact isIso_comp LN.Ho hinv_hom (isIso_comp LN.Ho hεY ⟨isoY.inv, isoY.hom_inv, isoY.inv_hom⟩)
  · intro hRB
    rw [(part1 A).2]
    intro Z
    obtain ⟨X, ⟨isoX⟩⟩ := LM.ess_surj Z
    have hηX : IsIso LM.Ho (η.app (LM.loc.obj X)) := by
      have hfac := LM.liftNat_fac (hcomp_RGLF.symm ▸ η_raw) X
      dsimp only [η]
      rw [hfac]
      have hweq : M.W (M.C.comp (QA.adj.unit.app (M.Q.obj X)) (QA.G.map (N.r.app (QA.F.obj (M.Q.obj X))))) :=
        hRB (M.Q.obj X) (M.q_cof X)
      have hiso_raw : IsIso LM.Ho (η_raw.app X) :=
        isIso_comp LM.Ho (isIso_inv LM.Ho (LM.inverts (M.q.app X) (M.q_weq X)))
          (isIso_of_isoInv LM.Ho (LM.inverts _ hweq))
      have hcast_iso : ∀ {L1 L2 : Functor M.C LM.Ho} (heq : L1 = L2)
          (α : NatTrans (compFunctor LM.loc (idFunctor LM.Ho)) L1),
          IsIso LM.Ho (α.app X) → IsIso LM.Ho ((heq ▸ α : NatTrans _ L2).app X) := by
        intro _ _ heq _ h; cases heq; exact h
      exact hcast_iso hcomp_RGLF.symm η_raw hiso_raw
    have hnat := η.natural isoX.inv
    dsimp only [idFunctor, compFunctor] at hnat
    have hhom_iso : IsIso LM.Ho (RG.map (LF.map isoX.hom)) :=
      ⟨RG.map (LF.map isoX.inv),
       by rw [← RG.map_comp, ← LF.map_comp, isoX.hom_inv, LF.map_id, RG.map_id],
       by rw [← RG.map_comp, ← LF.map_comp, isoX.inv_hom, LF.map_id, RG.map_id]⟩
    have hηZ : η.app Z = LM.Ho.comp isoX.inv (LM.Ho.comp (η.app (LM.loc.obj X)) (RG.map (LF.map isoX.hom))) := by
      dsimp only [idFunctor, compFunctor]
      rw [← LM.Ho.comp_assoc, hnat, LM.Ho.comp_assoc, ← RG.map_comp, ← LF.map_comp, isoX.inv_hom,
          LF.map_id, RG.map_id, LM.Ho.comp_id]
    rw [hηZ]
    exact isIso_comp LM.Ho ⟨isoX.hom, isoX.inv_hom, isoX.hom_inv⟩ (isIso_comp LM.Ho hηX hhom_iso)

/-! ## Part 3: Non-Simplicial Quillen Left Bousfield Localization Between Simplicial Categories -/

private def carrier12 : Bool → Type
  | false => Unit
  | true => Bool

private def fin12Cat : Cat where
  Obj := Bool
  Hom a b := carrier12 a → carrier12 b
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def fin12M : HomotopicalCat where
  C := fin12Cat
  W f := IsIso fin12Cat f
  w_id X := ⟨fun x => x, rfl, rfl⟩
  w_comp hf hg := isIso_comp fin12Cat hf hg
  w_cancel_left := fun {X Y Z} {f g} hf hfg => by
    obtain ⟨f', hf1, hf2⟩ := hf
    have : g = fin12Cat.comp f' (fin12Cat.comp f g) := by
      rw [← fin12Cat.comp_assoc, hf2, fin12Cat.id_comp]
    rw [this]
    exact isIso_comp fin12Cat ⟨f, hf2, hf1⟩ hfg
  w_cancel_right := fun {X Y Z} {f g} hg hfg => by
    obtain ⟨g', hg1, hg2⟩ := hg
    have : f = fin12Cat.comp (fin12Cat.comp f g) g' := by
      rw [fin12Cat.comp_assoc, hg1, fin12Cat.comp_id]
    rw [this]
    exact isIso_comp fin12Cat hfg ⟨g, hg2, hg1⟩
  IsCof _ := True
  IsFib _ := True
  Q := idFunctor fin12Cat
  q := ⟨fun X => fin12Cat.id X, fun _ => rfl⟩
  q_cof _ := trivial
  q_weq X := ⟨fun x => x, rfl, rfl⟩
  R := idFunctor fin12Cat
  r := ⟨fun X => fin12Cat.id X, fun _ => rfl⟩
  r_fib _ := trivial
  r_weq X := ⟨fun x => x, rfl, rfl⟩

private def constFalseFunctor : Functor fin12Cat fin12Cat where
  obj _ := false
  map _ := fun _ => ()
  map_id _ := rfl
  map_comp _ _ := rfl

private def fin12N : HomotopicalCat where
  C := fin12Cat
  W _ := True
  w_id _ := trivial
  w_comp _ _ := trivial
  w_cancel_left _ _ := trivial
  w_cancel_right _ _ := trivial
  IsCof _ := True
  IsFib Y := Y = false
  Q := idFunctor fin12Cat
  q := ⟨fun X => fin12Cat.id X, fun _ => rfl⟩
  q_cof _ := trivial
  q_weq _ := trivial
  R := constFalseFunctor
  r := ⟨fun _ => fun _ => (), fun _ => rfl⟩
  r_fib _ := rfl
  r_weq _ := trivial

private def fin12CM : HasCylTensor fin12M where
  cyl X := X
  i0 X := fin12Cat.id X
  i1 X := fin12Cat.id X
  proj X := fin12Cat.id X
  proj_i0 _ := rfl
  proj_i1 _ := rfl
  proj_weq _ := ⟨fun x => x, rfl, rfl⟩

private def fin12CN : HasCylTensor fin12N where
  cyl _ := true
  i0
    | false => fun _ => false
    | true => fun x => x
  i1
    | false => fun _ => true
    | true => fun x => x
  proj
    | false => fun _ => ()
    | true => fun x => x
  proj_i0
    | false => rfl
    | true => rfl
  proj_i1
    | false => rfl
    | true => rfl
  proj_weq _ := trivial

private noncomputable def fin12LocM : Localization fin12M where
  Ho := fin12Cat
  loc := idFunctor fin12Cat
  inverts _ hf := ⟨Classical.choose hf, (Classical.choose_spec hf).1, (Classical.choose_spec hf).2⟩
  lift H _ := H
  lift_fac _ _ := rfl
  liftNat α := α
  liftNat_fac _ _ := rfl
  liftNat_uniq _ _ h := natTrans_ext h
  ess_surj X := ⟨X, ⟨⟨fin12Cat.id X, fin12Cat.id X, rfl, rfl⟩⟩⟩

private def indiscreteBool : Cat where
  Obj := Bool
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def fin12LocN : Localization fin12N where
  Ho := indiscreteBool
  loc := {
    obj := fun X => X
    map := fun _ => ()
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  inverts _ _ := ⟨(), rfl, rfl⟩
  lift {D} H hH := {
    obj := H.obj
    map := fun {X Y} _ =>
      match X, Y with
      | false, false => D.id (H.obj false)
      | false, true => H.map (fun _ => false)
      | true, false => H.map (fun _ => ())
      | true, true => D.id (H.obj true)
    map_id := fun X => by cases X <;> rfl
    map_comp := fun {X Y Z} _ _ => by
      have hft : D.comp (H.map (X := false) (Y := true) (fun _ => false))
          (H.map (X := true) (Y := false) (fun _ => ())) = D.id (H.obj false) :=
        (H.map_comp (X := false) (Y := true) (Z := false) (fun _ => false) (fun _ => ())).symm.trans (H.map_id false)
      have htf : D.comp (H.map (X := true) (Y := false) (fun _ => ()))
          (H.map (X := false) (Y := true) (fun _ => false)) = D.id (H.obj true) := by
        have hiso := hH (X := false) (Y := true) (fun _ => false) trivial
        have heq : H.map (X := true) (Y := false) (fun _ => ()) = hiso.inv :=
          iso_inv_unique D hft hiso.inv_hom
        rw [heq]; exact hiso.inv_hom
      cases X <;> cases Y <;> cases Z <;> simp only [D.id_comp, D.comp_id, hft, htf]
  }
  lift_fac {D} H hH := by
    refine functor_ext (G := H) (fun _ => rfl) ?_
    intro X Y f
    dsimp only [compFunctor]
    cases X <;> cases Y
    · have hf : f = fin12N.C.id false := funext (fun x => by cases x; rfl)
      dsimp only
      exact (H.map_id false).symm.trans (congrArg H.map hf.symm)
    · have h1 : D.comp (H.map f) (H.map (X := true) (Y := false) (fun _ => ())) = D.id (H.obj false) :=
        (H.map_comp (Z := false) f (fun _ => ())).symm.trans (H.map_id false)
      have h2 : D.comp (H.map (X := false) (Y := true) (fun _ => false))
          (H.map (X := true) (Y := false) (fun _ => ())) = D.id (H.obj false) :=
        (H.map_comp (X := false) (Y := true) (Z := false) (fun _ => false) (fun _ => ())).symm.trans (H.map_id false)
      have hiso := hH (X := true) (Y := false) (fun _ => ()) trivial
      dsimp only
      calc H.map (X := false) (Y := true) (fun _ => false)
          = D.comp (H.map (X := false) (Y := true) (fun _ => false)) (D.id (H.obj true)) := (D.comp_id _).symm
        _ = D.comp (H.map (X := false) (Y := true) (fun _ => false))
              (D.comp (H.map (X := true) (Y := false) (fun _ => ())) hiso.inv) := by rw [hiso.hom_inv]
        _ = D.comp (D.comp (H.map (X := false) (Y := true) (fun _ => false))
              (H.map (X := true) (Y := false) (fun _ => ()))) hiso.inv := (D.comp_assoc _ _ _).symm
        _ = D.comp (D.comp (H.map f) (H.map (X := true) (Y := false) (fun _ => ()))) hiso.inv := by rw [h2, ← h1]
        _ = D.comp (H.map f) (D.comp (H.map (X := true) (Y := false) (fun _ => ())) hiso.inv) := D.comp_assoc _ _ _
        _ = H.map f := by rw [hiso.hom_inv, D.comp_id]
    · have hf : f = fun _ : Bool => () := funext (fun _ => rfl)
      dsimp only
      exact congrArg H.map hf.symm
    · have h1 : D.comp (H.map f) (H.map (X := true) (Y := false) (fun _ => ())) =
          H.map (X := true) (Y := false) (fun _ => ()) :=
        (H.map_comp (Z := false) f (fun _ => ())).symm
      have hiso := hH (X := true) (Y := false) (fun _ => ()) trivial
      dsimp only
      calc D.id (H.obj true)
          = D.comp (H.map (X := true) (Y := false) (fun _ => ())) hiso.inv := hiso.hom_inv.symm
        _ = D.comp (D.comp (H.map f) (H.map (X := true) (Y := false) (fun _ => ()))) hiso.inv := by rw [h1]
        _ = D.comp (H.map f) (D.comp (H.map (X := true) (Y := false) (fun _ => ())) hiso.inv) := D.comp_assoc _ _ _
        _ = H.map f := by rw [hiso.hom_inv, D.comp_id]
  liftNat {D K L} α := {
    app := α.app
    natural := fun {X Y} _ => by
      cases X <;> cases Y
      · exact α.natural (fin12Cat.id false)
      · exact α.natural (X := false) (Y := true) (fun _ => false)
      · exact α.natural (X := true) (Y := false) (fun _ => ())
      · exact α.natural (fin12Cat.id true)
  }
  liftNat_fac _ _ := rfl
  liftNat_uniq _ _ h := natTrans_ext h
  ess_surj X := ⟨X, ⟨⟨(), (), rfl, rfl⟩⟩⟩

private def fin12QA : QuillenAdj fin12M fin12N where
  F := idFunctor fin12Cat
  G := idFunctor fin12Cat
  adj := {
    unit := ⟨fun X => fin12Cat.id X, fun _ => rfl⟩
    counit := ⟨fun Y => fin12Cat.id Y, fun _ => rfl⟩
    left_triangle := fun _ => rfl
    right_triangle := fun _ => rfl
  }
  F_weq_cof _ _ _ _ := trivial
  G_weq_fib := fun {X Y} hX hY f _ => by
    subst hX; subst hY
    refine ⟨fun x => x, funext (fun x => by cases x; rfl), funext (fun x => by cases x; rfl)⟩

private theorem part3 :
    ∃ (M N : HomotopicalCat) (CM : HasCylTensor M) (CN : HasCylTensor N)
      (LM : Localization M) (LN : Localization N)
      (QA : QuillenAdj M N)
      (LF : Functor LM.Ho LN.Ho) (RG : Functor LN.Ho LM.Ho)
      (_ : Adjunction LF RG),
      IsLeftBousfield QA ∧
      (∃ (X Y : M.C.Obj) (f : M.C.Hom X Y),
        N.W (QA.F.map f) ∧ ¬ M.W f) ∧
      ¬ PreservesCylTensor CM CN QA.F ∧
      IsFullyFaithful RG := by
  obtain ⟨LF, RG, adj, hLB_ff, _⟩ := part2 fin12M fin12N fin12QA fin12LocM fin12LocN
  have hLB : IsLeftBousfield fin12QA := fun _ _ => trivial
  refine ⟨fin12M, fin12N, fin12CM, fin12CN, fin12LocM, fin12LocN, fin12QA, LF, RG, adj, hLB, ?_, ?_, hLB_ff hLB⟩
  · refine ⟨false, true, fun _ => false, trivial, ?_⟩
    rintro ⟨g, _, hgf⟩
    have h2 := congrFun hgf true
    dsimp only [fin12Cat] at h2
    exact Bool.false_ne_true h2
  · intro hpres
    obtain ⟨iso⟩ := hpres false
    have h1 := congrFun iso.inv_hom false
    have h2 := congrFun iso.inv_hom true
    dsimp only [fin12N, fin12Cat, fin12QA, idFunctor, fin12CM, fin12CN] at h1 h2
    exact Bool.false_ne_true (h1.symm.trans h2)

end OMA.S_mo_395357

theorem OMA.solution : type_of% @OMA.S_mo_395357.main :=
  ⟨OMA.S_mo_395357.part1,
   OMA.S_mo_395357.part2,
   OMA.S_mo_395357.part3⟩
