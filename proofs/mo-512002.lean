import OMAStatements.S_mo_512002

open OMA.S_mo_512002

namespace OMA_mo_512002

-- ============================================================================
-- Part 1: Constructive Yoneda colimit universality
-- ============================================================================

private def yonedaColimIsPShColimit {J C : SmallCat} (D : Functor J C) :
    IsPShColimit (yonedaColimCocone D) where
  factor := fun {Y} d => {
    app := fun A => Quotient.lift (fun p => (d.leg p.1).app A p.2) (by
      intro p q h
      induction h with
      | step u f =>
        have hc := d.comm u
        have h1 : (pshComp (yoMap (D.map u)) (d.leg _)).app A f = (d.leg _).app A f :=
          congrArg (fun φ : PShHom _ Y => φ.app A f) hc
        exact h1.symm
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2)
    naturality := fun {A B} u x => by
      induction x using Quotient.ind with
      | _ p => exact (d.leg p.1).naturality u p.2
  }
  factor_comm := fun _ _ => rfl
  uniq := fun d f hf => by
    cases f with | mk app nat =>
    congr
    funext A x
    induction x using Quotient.ind with
    | _ p =>
      have h1 : (pshComp ((yonedaColimCocone D).leg p.1) ⟨app, nat⟩).app A p.2 = (d.leg p.1).app A p.2 :=
        congrArg (fun φ : PShHom _ _ => φ.app A p.2) (hf p.1)
      exact h1

-- ============================================================================
-- Part 2: Filteredness transfer without Choice
-- ============================================================================

private def elemCatFiltered {K : SmallCat -> Type} {C : SmallCat}
    (hPres : YonedaColimPreservesFiltered K C)
    {J : SmallCat} (hJ : IsFilteredBy K J) (D : Functor J C) :
    IsFilteredBy K (ElemCat (yonedaColim D)) := by
  intro I hKI D'
  rcases hPres hJ D hKI D' with ⟨j, legs, hmk, hcomm⟩
  refine ⟨⟨D.obj j, Quotient.mk (yonedaColimSetoid D (D.obj j)) ⟨j, C.id (D.obj j)⟩⟩, ?_⟩
  exact {
    leg := fun i => ⟨legs i, by
      change Quotient.mk (yonedaColimSetoid D (D'.obj i).1) ⟨j, C.comp (legs i) (C.id (D.obj j))⟩ = (D'.obj i).2
      rw [C.comp_id]
      exact hmk i⟩
    comm := fun u => Subtype.ext (hcomm u)
  }

-- ============================================================================
-- Part 3: Constructive colimit from self-cocone + split idempotents
-- ============================================================================

private def representableOfSelfCocone {C : SmallCat} {X : Presheaf C}
    (hSplit : HasSplitIdempotents C) (hSelf : HasSelfCocone (ElemCat X)) :
    IsRepresentable X := by
  rcases hSelf with ⟨⟨A, x⟩, cc⟩
  let leg : (B : C.Obj) -> X.obj B -> C.Hom B A := fun B y => (cc.leg ⟨B, y⟩).1
  have hleg_map : ∀ (B : C.Obj) (y : X.obj B), X.map (leg B y) x = y := fun B y => (cc.leg ⟨B, y⟩).2
  have hleg_comm : ∀ {B1 B2 : C.Obj} (u : C.Hom B1 B2) (y : X.obj B2),
      C.comp u (leg B2 y) = leg B1 (X.map u y) := fun {B1 B2} u y =>
    congrArg Subtype.val (cc.comm (j := ⟨B1, X.map u y⟩) (k := ⟨B2, y⟩) ⟨u, rfl⟩)
  let e : C.Hom A A := leg A x
  have he_map : X.map e x = x := hleg_map A x
  have he_idem : C.comp e e = e := congrArg Subtype.val (cc.comm (cc.leg ⟨A, x⟩))
  rcases hSplit e he_idem with ⟨R, r, s, hsr, hrs⟩
  let xR : X.obj R := X.map s x
  let hom : PShHom (yo C R) X := {
    app := fun _ f => X.map f xR
    naturality := fun u f => X.map_comp u f xR
  }
  let inv : PShHom X (yo C R) := {
    app := fun B y => C.comp (leg B y) r
    naturality := fun {B1 B2} u y => by
      dsimp only [yo]
      rw [← hleg_comm u y, C.comp_assoc]
  }
  refine ⟨R, ⟨hom, inv, ?_, ?_⟩⟩
  · dsimp only [pshComp, pshId, hom, inv]
    congr
    funext B f
    let f' : C.Hom B R := f
    have hc : C.comp (C.comp f' s) e = leg B (X.map f' xR) := by
      have h := hleg_comm (C.comp f' s) x
      rw [X.map_comp] at h
      exact h
    change C.comp (leg B (X.map f' xR)) r = f'
    rw [← hc, ← hrs, C.comp_assoc f' s, ← C.comp_assoc s r s, hsr, C.id_comp, C.comp_assoc, hsr, C.comp_id]
  · dsimp only [pshComp, pshId, hom, inv]
    congr
    funext B y
    dsimp only [xR]
    rw [← X.map_comp, C.comp_assoc, hrs, X.map_comp, he_map, hleg_map B y]

private def colimitOfRepresentable {J C : SmallCat} (D : Functor J C)
    (hRep : IsRepresentable (yonedaColim D)) : ColimitCocone D := by
  let hColim := yonedaColimIsPShColimit D
  rcases hRep with ⟨R, iso⟩
  have hhom_inv : ∀ A x, iso.inv.app A (iso.hom.app A x) = x := fun A x =>
    congrArg (fun φ : PShHom _ _ => φ.app A x) iso.hom_inv
  have hinv_hom : ∀ A x, iso.hom.app A (iso.inv.app A x) = x := fun A x =>
    congrArg (fun φ : PShHom _ _ => φ.app A x) iso.inv_hom
  let coc : Cocone D R := {
    leg := fun j => iso.inv.app (D.obj j) (((yonedaColimCocone D).leg j).app (D.obj j) (C.id (D.obj j)))
    comm := fun {j k} u => by
      have h1 : pshComp (yoMap (D.map u)) ((yonedaColimCocone D).leg k) = (yonedaColimCocone D).leg j :=
        (yonedaColimCocone D).comm u
      have h2 := congrArg (fun φ : PShHom _ _ => iso.inv.app (D.obj j) (φ.app (D.obj j) (C.id (D.obj j)))) h1
      dsimp only [pshComp, yoMap] at h2
      rw [C.id_comp] at h2
      have h3 : ((yonedaColimCocone D).leg k).app (D.obj j) (D.map u) =
          (yonedaColim D).map (D.map u) (((yonedaColimCocone D).leg k).app (D.obj k) (C.id (D.obj k))) := by
        have hn := ((yonedaColimCocone D).leg k).naturality (D.map u) (C.id (D.obj k))
        dsimp only [yo] at hn
        rw [C.comp_id] at hn
        exact hn
      rw [h3, iso.inv.naturality] at h2
      exact h2
  }
  refine ⟨R, coc, ?_⟩
  let dToPSh : {B : C.Obj} -> Cocone D B -> PShCocone D (yo C B) := fun d => {
    leg := fun j => yoMap (d.leg j)
    comm := fun {j k} u => by
      dsimp only [pshComp, yoMap]
      congr
      funext A f
      let f' : C.Hom A (D.obj j) := f
      exact (C.comp_assoc f' (D.map u) (d.leg k)).trans (by rw [d.comm u])
  }
  exact {
    factor := fun {B} d => (hColim.factor (dToPSh d)).app R (iso.hom.app R (C.id R))
    factor_comm := fun {B} d j => by
      have hn := (hColim.factor (dToPSh d)).naturality (coc.leg j) (iso.hom.app R (C.id R))
      dsimp only [yo] at hn
      refine hn.symm.trans ?_
      rw [← iso.hom.naturality (coc.leg j) (C.id R)]
      have h1 : (yo C R).map (coc.leg j) (C.id R) = coc.leg j := C.comp_id _
      rw [h1]
      dsimp only [coc]
      rw [hinv_hom]
      have hfc := hColim.factor_comm (dToPSh d) j
      have h2 := congrArg (fun φ : PShHom _ _ => φ.app (D.obj j) (C.id (D.obj j))) hfc
      dsimp only [pshComp, dToPSh, yoMap] at h2
      rw [C.id_comp] at h2
      exact h2
    uniq := fun {B} d f hf => by
      let ψ : PShHom (yonedaColim D) (yo C B) := pshComp iso.inv (yoMap f)
      have hψ : ψ = hColim.factor (dToPSh d) := by
        apply hColim.uniq (dToPSh d) ψ
        intro j
        apply (yonedaEquiv (D.obj j) (yo C B)).injective
        change C.comp (coc.leg j) f = C.comp (C.id (D.obj j)) (d.leg j)
        rw [C.id_comp]
        exact hf j
      have h1 := congrArg (fun φ : PShHom _ _ => φ.app R (iso.hom.app R (C.id R))) hψ
      dsimp only [ψ, pshComp, yoMap] at h1
      rw [hhom_inv R (C.id R), C.id_comp] at h1
      exact h1
  }

-- ============================================================================
-- Part 4: Choice-free accessibility
-- ============================================================================

private lemma part4 {K : SmallCat -> Type} {C : SmallCat}
    (hSplit : Nonempty (HasSplitIdempotents C))
    (hPres : Nonempty (YonedaColimPreservesFiltered K C))
    (hBound : Nonempty (ChoiceFreeSmallBound K C))
    (hPresent : Nonempty ((A : C.Obj) -> IsPresentableBy K A)) :
    Nonempty (IsConstructivelyAccessible K C) := by
  rcases hSplit with ⟨hS⟩
  rcases hPres with ⟨hP⟩
  rcases hBound with ⟨hB⟩
  rcases hPresent with ⟨hPr⟩
  exact ⟨{
    hasColimit := fun hJ D =>
      colimitOfRepresentable D (representableOfSelfCocone hS (hB hJ D (elemCatFiltered hP hJ D)))
    presentable := hPr
  }⟩

-- ============================================================================
-- Part 5: Non-degenerate witnesses
-- ============================================================================

private lemma nonSplit_no_split : HasSplitIdempotents nonSplitCat -> False := by
  intro hS
  rcases hS (A := ()) Mon2.idem rfl with ⟨_, r, s, hsr, hrs⟩
  cases r <;> cases s <;> simp [nonSplitCat, mon2Mul] at hsr hrs

private lemma nonSplitChain_no_colimit : ColimitCocone nonSplitChain -> False := by
  rintro ⟨_, c, hc⟩
  have hleg : ∀ n : Nat, c.leg n = Mon2.idem := by
    intro n
    have h1 := c.comm (j := n) (k := n + 1) ⟨Nat.le_succ n⟩
    have hneq : Nat.beq n (n + 1) = false := by
      cases hb : Nat.beq n (n + 1)
      · rfl
      · have heq := Nat.eq_of_beq_eq_true hb; omega
    dsimp only [nonSplitChain, nonSplitCat, natCat] at h1
    change mon2Mul (if Nat.beq n (n + 1) then Mon2.one else Mon2.idem) (c.leg (n + 1)) = c.leg n at h1
    rw [hneq] at h1
    cases h2 : c.leg (n + 1) <;> rw [h2] at h1 <;> exact h1.symm
  have h1 : Mon2.one = hc.factor c := hc.uniq c Mon2.one (fun n => by
    dsimp only [nonSplitCat]; rw [hleg n]; rfl)
  have h2 : Mon2.idem = hc.factor c := hc.uniq c Mon2.idem (fun n => by
    dsimp only [nonSplitCat]; rw [hleg n]; rfl)
  have h3 : Mon2.one = Mon2.idem := h1.trans h2.symm
  exact Mon2.noConfusion h3

private def splitIdemCatHasSplit : HasSplitIdempotents splitIdemCat := by
  intro A e _
  cases A with
  | unitObj =>
    cases e with
    | one => exact ⟨SplitObj.unitObj, Mon2.one, Mon2.one, rfl, rfl⟩
    | idem => exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩
  | idemObj =>
    cases e
    exact ⟨SplitObj.idemObj, (), (), rfl, rfl⟩

private def splitChainColimit : ColimitCocone splitChain where
  apex := SplitObj.idemObj
  cocone := { leg := fun _ => (), comm := fun _ => rfl }
  isColimit := {
    factor := fun {B} _ => by cases B <;> exact ()
    factor_comm := fun {B} d j => by
      cases B with
      | idemObj => rfl
      | unitObj =>
        let n : Nat := j
        have h1 := d.comm (j := n) (k := n + 1) ⟨Nat.le_succ n⟩
        have hneq : Nat.beq n (n + 1) = false := by
          cases hb : Nat.beq n (n + 1)
          · rfl
          · have heq := Nat.eq_of_beq_eq_true hb; omega
        dsimp only [splitChain, compFunctor, nonSplitChain, inclSplitCat, splitIdemCat, splitComp, natCat] at h1 ⊢
        change mon2Mul (if Nat.beq n (n + 1) then Mon2.one else Mon2.idem) (d.leg (n + 1)) = d.leg n at h1
        rw [hneq] at h1
        cases h2 : d.leg (n + 1) <;> rw [h2] at h1 <;> exact h1
    uniq := fun {B} _ f _ => by cases B <;> cases f <;> rfl
  }

private def colimitOfSelfCocone {J C : SmallCat} (D : Functor J C)
    (hSplit : HasSplitIdempotents C) (hSelf : HasSelfCocone J) : ColimitCocone D := by
  rcases hSelf with ⟨j0, cc⟩
  let l : (j : J.Obj) -> J.Hom j j0 := fun j => cc.leg j
  have hl_comm : ∀ {j k : J.Obj} (u : J.Hom j k), J.comp u (l k) = l j := fun u => cc.comm u
  let e : C.Hom (D.obj j0) (D.obj j0) := D.map (l j0)
  have he : C.comp e e = e := by
    dsimp only [e]
    rw [← D.map_comp, hl_comm (l j0)]
  rcases hSplit e he with ⟨R, r, s, hsr, hrs⟩
  refine ⟨R, {
    leg := fun j => C.comp (D.map (l j)) r
    comm := fun u => by rw [← C.comp_assoc, ← D.map_comp, hl_comm u]
  }, {
    factor := fun d => C.comp s (d.leg j0)
    factor_comm := fun d j => by
      rw [C.comp_assoc, ← C.comp_assoc r s (d.leg j0), hrs]
      dsimp only [e]
      rw [← C.comp_assoc, ← D.map_comp, hl_comm (l j), d.comm (l j)]
    uniq := fun d f hf => by
      have h0 := hf j0
      have h1 := congrArg (C.comp s) h0
      rw [← C.comp_assoc, ← C.comp_assoc] at h1
      change C.comp (C.comp (C.comp s e) r) f = C.comp s (d.leg j0) at h1
      rw [← hrs, ← C.comp_assoc s r s, hsr, C.id_comp, hsr, C.id_comp] at h1
      exact h1
  }⟩

end OMA_mo_512002

theorem OMA.solution : type_of% @OMA.S_mo_512002.main := by
  refine ⟨fun {_ _} D => ⟨OMA_mo_512002.yonedaColimIsPShColimit D⟩,
          fun {_ _} ⟨hP⟩ {_} ⟨hJ⟩ D => ⟨OMA_mo_512002.elemCatFiltered hP hJ D⟩,
          fun {_ _} D ⟨hS⟩ ⟨hSelf⟩ =>
            ⟨⟨OMA_mo_512002.representableOfSelfCocone hS hSelf⟩,
             ⟨OMA_mo_512002.colimitOfRepresentable D (OMA_mo_512002.representableOfSelfCocone hS hSelf)⟩⟩,
          fun {_ _} hS hP hB hPr => OMA_mo_512002.part4 hS hP hB hPr,
          ⟨OMA_mo_512002.nonSplit_no_split,
           OMA_mo_512002.nonSplitChain_no_colimit,
           ⟨OMA_mo_512002.splitIdemCatHasSplit⟩,
           ⟨OMA_mo_512002.splitChainColimit⟩,
           fun {_} ⟨hFin⟩ ⟨hFilt⟩ D =>
             ⟨OMA_mo_512002.colimitOfSelfCocone D OMA_mo_512002.splitIdemCatHasSplit (hFilt hFin (idFunctor _))⟩⟩⟩
