import OMAStatements.S_mo_323123

namespace OMA_mo_323123

open OMA.S_mo_323123

universe u

-- ============================================================================
-- Part 1: Adjunction U ⊣ F and preservation of directed colimits by U
-- ============================================================================

private def adjTo {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X : C.Obj}
    (α : ComodHom M (cofreeComod A X)) : C.Hom M.carrier X :=
  C.comp (A.counit X) α.hom

private def adjInv {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X : C.Obj}
    (f : C.Hom M.carrier X) : ComodHom M (cofreeComod A X) where
  hom := C.comp (A.map f) M.coact
  comm := by
    change C.comp (A.map (C.comp (A.map f) M.coact)) M.coact =
      C.comp (A.comult X) (C.comp (A.map f) M.coact)
    rw [A.map_comp, C.comp_assoc, ← M.coassoc_law, ← C.comp_assoc, A.comult_nat, C.comp_assoc]

private lemma adjInv_adjTo {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X : C.Obj}
    (α : ComodHom M (cofreeComod A X)) : adjInv A (adjTo A α) = α := by
  cases α with
  | mk hom comm =>
    dsimp [adjInv, adjTo]
    congr 1
    let h : C.Hom M.carrier (A.obj X) := hom
    have hc : C.comp (A.map h) M.coact = C.comp (A.comult X) h := comm
    change C.comp (A.map (C.comp (A.counit X) h)) M.coact = h
    rw [A.map_comp, C.comp_assoc, hc, ← C.comp_assoc, A.right_counit, C.id_comp]

private lemma adjTo_adjInv {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X : C.Obj}
    (f : C.Hom M.carrier X) : adjTo A (adjInv A f) = f := by
  change C.comp (A.counit X) (C.comp (A.map f) M.coact) = f
  rw [← C.comp_assoc, ← A.counit_nat, C.comp_assoc, M.counit_law, C.comp_id]

private lemma adjTo_nat {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X Y : C.Obj}
    (k : C.Hom X Y) (α : ComodHom M (cofreeComod A X)) :
    adjTo A ((ComodCat A).comp (cofreeMap A k) α) = C.comp k (adjTo A α) := by
  let αh : C.Hom M.carrier (A.obj X) := α.hom
  change C.comp (A.counit Y) (C.comp (A.map k) αh) = C.comp k (C.comp (A.counit X) αh)
  rw [← C.comp_assoc, ← A.counit_nat, C.comp_assoc]

private lemma adjInv_comp {C : Cat.{u}} (A : Comonad C) {M N : Comod A} {X : C.Obj}
    (f : C.Hom N.carrier X) (g : ComodHom M N) :
    (ComodCat A).comp (adjInv A f) g = adjInv A (C.comp f g.hom) := by
  dsimp [ComodCat, adjInv]
  congr 1
  change C.comp (C.comp (A.map f) N.coact) g.hom = C.comp (A.map (C.comp f g.hom)) M.coact
  rw [C.comp_assoc, ← g.comm, ← C.comp_assoc, ← A.map_comp]

private lemma forget_preserves_colimit {C : Cat.{u}} (A : Comonad C) {I : DirectedPoset.{u}}
    {D : Diagram I (ComodCat A)} {c : Cocone D}
    (hc : Nonempty (IsColimit D c)) :
    Nonempty (IsColimit (forgetDiagram A D) (forgetCocone A c)) := by
  rcases hc with ⟨colim⟩
  let liftCocone (c' : Cocone (forgetDiagram A D)) : Cocone D :=
    { pt := cofreeComod A c'.pt
      inj := fun i => adjInv A (c'.inj i)
      compat := fun {i j} h => by
        let Di : Comod A := D.obj i
        let Dj : Comod A := D.obj j
        let f : ComodHom Di Dj := D.map h
        let cj : C.Hom Dj.carrier c'.pt := c'.inj j
        let ci : C.Hom Di.carrier c'.pt := c'.inj i
        have hc' : C.comp cj f.hom = ci := c'.compat h
        exact (adjInv_comp A cj f).trans (congrArg (adjInv A) hc') }
  refine ⟨{
    desc := fun c' => adjTo A (colim.desc (liftCocone c'))
    fac := fun c' i => by
      let Di : Comod A := D.obj i
      let P : Comod A := c.pt
      let ci : ComodHom Di P := c.inj i
      let dh : C.Hom P.carrier (A.obj c'.pt) := (colim.desc (liftCocone c')).hom
      have hfac : C.comp dh ci.hom = (adjInv A (c'.inj i)).hom :=
        congrArg ComodHom.hom (colim.fac (liftCocone c') i)
      change C.comp (C.comp (A.counit c'.pt) dh) ci.hom = c'.inj i
      rw [C.comp_assoc, hfac]
      exact adjTo_adjInv A (c'.inj i)
    uniq := fun c' u hu => by
      have huniq : adjInv A u = colim.desc (liftCocone c') := by
        apply colim.uniq (liftCocone c')
        intro i
        let Di : Comod A := D.obj i
        let P : Comod A := c.pt
        let ci : ComodHom Di P := c.inj i
        let u' : C.Hom P.carrier c'.pt := u
        have hui : C.comp u' ci.hom = c'.inj i := hu i
        exact (adjInv_comp A u' ci).trans (congrArg (adjInv A) hui)
      rw [← adjTo_adjInv A u, huniq]
  }⟩

-- ============================================================================
-- Part 2: Creation of directed colimits, F preserves colimits, compactness
-- ============================================================================

private lemma cofree_preserves_colimit {C : Cat.{u}} (A : Comonad C)
    (hA : PreservesDirectedColimits A)
    {I : DirectedPoset.{u}} {D : Diagram I C} {c : Cocone D}
    (hc : Nonempty (IsColimit D c)) :
    Nonempty (IsColimit (cofreeDiagram A D) (cofreeCocone A c)) := by
  rcases hA hc with ⟨colimA⟩
  refine ⟨{
    desc := fun c' =>
      { hom := colimA.desc (forgetCocone A c')
        comm := by
          let P : Comod A := c'.pt
          let d : C.Hom (A.obj c.pt) P.carrier := colimA.desc (forgetCocone A c')
          let cTarget : Cocone (mapDiagramComonad A D) :=
            { pt := A.obj P.carrier
              inj := fun i => C.comp (A.map (c'.inj i).hom) (A.comult (D.obj i))
              compat := fun {i j} h => by
                let c'j : C.Hom (A.obj (D.obj j)) P.carrier := (c'.inj j).hom
                let c'i : C.Hom (A.obj (D.obj i)) P.carrier := (c'.inj i).hom
                have hcomp : C.comp c'j (A.map (D.map h)) = c'i :=
                  congrArg ComodHom.hom (c'.compat h)
                change C.comp (C.comp (A.map c'j) (A.comult (D.obj j))) (A.map (D.map h)) =
                  C.comp (A.map c'i) (A.comult (D.obj i))
                rw [C.comp_assoc, ← A.comult_nat (D.map h), ← C.comp_assoc, ← A.map_comp, hcomp] }
          have h1 : C.comp (A.map d) (A.comult c.pt) = colimA.desc cTarget := by
            apply colimA.uniq cTarget
            intro i
            let c'i : C.Hom (A.obj (D.obj i)) P.carrier := (c'.inj i).hom
            have hfac : C.comp d (A.map (c.inj i)) = c'i := colimA.fac (forgetCocone A c') i
            change C.comp (C.comp (A.map d) (A.comult c.pt)) (A.map (c.inj i)) =
              C.comp (A.map c'i) (A.comult (D.obj i))
            rw [C.comp_assoc, ← A.comult_nat (c.inj i), ← C.comp_assoc, ← A.map_comp, hfac]
          have h2 : C.comp c'.pt.coact (colimA.desc (forgetCocone A c')) =
              colimA.desc cTarget := by
            apply colimA.uniq cTarget
            intro i
            let P : Comod A := c'.pt
            let d : C.Hom (A.obj c.pt) P.carrier := colimA.desc (forgetCocone A c')
            let c'i : ComodHom (cofreeComod A (D.obj i)) P := c'.inj i
            have hfac : C.comp d (A.map (c.inj i)) = c'i.hom := colimA.fac (forgetCocone A c') i
            change C.comp (C.comp P.coact d) (A.map (c.inj i)) =
              C.comp (A.map c'i.hom) (A.comult (D.obj i))
            rw [C.comp_assoc, hfac]
            exact c'i.comm.symm
          exact h1.trans h2.symm }
    fac := fun c' i => by
      dsimp [ComodCat, cofreeCocone, cofreeMap]
      cases h : c'.inj i with
      | mk hom comm =>
        congr 1
        have hf := colimA.fac (forgetCocone A c') i
        dsimp [forgetCocone, mapCoconeComonad] at hf
        rw [h] at hf
        exact hf
    uniq := fun c' u hu => by
      cases u with
      | mk uhom ucomm =>
        change ComodHom.mk uhom ucomm = ComodHom.mk (colimA.desc (forgetCocone A c')) _
        congr 1
        apply colimA.uniq (forgetCocone A c') uhom
        intro i
        exact congrArg ComodHom.hom (hu i)
  }⟩

private lemma forget_creates_colimit {C : Cat.{u}} (A : Comonad C)
    (_hA : PreservesDirectedColimits A)
    {I : DirectedPoset.{u}} (D : Diagram I (ComodCat A))
    (c : Cocone (forgetDiagram A D))
    (hc : Nonempty (IsColimit (forgetDiagram A D) c)) :
    ∃ (M : Comod A) (cLift : Cocone D),
      M.carrier = c.pt ∧ Nonempty (IsColimit D cLift) := by
  rcases hc with ⟨colim⟩
  let cCoact : Cocone (forgetDiagram A D) :=
    { pt := A.obj c.pt
      inj := fun i => C.comp (A.map (c.inj i)) (D.obj i).coact
      compat := fun {i j} h => by
        let Di : Comod A := D.obj i
        let Dj : Comod A := D.obj j
        let f : ComodHom Di Dj := D.map h
        let cj : C.Hom Dj.carrier c.pt := c.inj j
        let ci : C.Hom Di.carrier c.pt := c.inj i
        have hc : C.comp cj f.hom = ci := c.compat h
        change C.comp (C.comp (A.map cj) Dj.coact) f.hom = C.comp (A.map ci) Di.coact
        rw [C.comp_assoc, ← f.comm, ← C.comp_assoc, ← A.map_comp, hc] }
  let ρ : C.Hom c.pt (A.obj c.pt) := colim.desc cCoact
  have hρ_fac : ∀ i, C.comp ρ (c.inj i) = C.comp (A.map (c.inj i)) (D.obj i).coact :=
    fun i => colim.fac cCoact i
  have hcounit : C.comp (A.counit c.pt) ρ = C.id c.pt := by
    have h1 : C.comp (A.counit c.pt) ρ = colim.desc c := by
      apply colim.uniq c
      intro i
      let Di : Comod A := D.obj i
      let ci : C.Hom Di.carrier c.pt := c.inj i
      have hfac : C.comp ρ ci = C.comp (A.map ci) Di.coact := hρ_fac i
      change C.comp (C.comp (A.counit c.pt) ρ) ci = ci
      rw [C.comp_assoc, hfac, ← C.comp_assoc, ← A.counit_nat, C.comp_assoc,
        Di.counit_law, C.comp_id]
    have h2 : C.id c.pt = colim.desc c := by
      apply colim.uniq c
      intro i; exact C.id_comp _
    exact h1.trans h2.symm
  have hcoassoc : C.comp (A.comult c.pt) ρ = C.comp (A.map ρ) ρ := by
    let cCoact2 : Cocone (forgetDiagram A D) :=
      { pt := A.obj (A.obj c.pt)
        inj := fun i => C.comp (A.map (A.map (c.inj i))) (C.comp (A.comult (D.obj i).carrier) (D.obj i).coact)
        compat := fun {i j} h => by
          let Di : Comod A := D.obj i
          let Dj : Comod A := D.obj j
          let f : ComodHom Di Dj := D.map h
          let cj : C.Hom Dj.carrier c.pt := c.inj j
          let ci : C.Hom Di.carrier c.pt := c.inj i
          have hc : C.comp cj f.hom = ci := c.compat h
          change C.comp (C.comp (A.map (A.map cj)) (C.comp (A.comult Dj.carrier) Dj.coact)) f.hom =
            C.comp (A.map (A.map ci)) (C.comp (A.comult Di.carrier) Di.coact)
          rw [C.comp_assoc, C.comp_assoc, ← f.comm, ← C.comp_assoc (A.comult Dj.carrier),
            ← A.comult_nat f.hom, ← C.comp_assoc (A.map (A.map cj)),
            ← C.comp_assoc (A.map (A.map cj)), ← A.map_comp, ← A.map_comp, hc, C.comp_assoc] }
    have h1 : C.comp (A.comult c.pt) ρ = colim.desc cCoact2 := by
      apply colim.uniq cCoact2
      intro i
      let Di : Comod A := D.obj i
      let ci : C.Hom Di.carrier c.pt := c.inj i
      have hfac : C.comp ρ ci = C.comp (A.map ci) Di.coact := hρ_fac i
      change C.comp (C.comp (A.comult c.pt) ρ) ci =
        C.comp (A.map (A.map ci)) (C.comp (A.comult Di.carrier) Di.coact)
      rw [C.comp_assoc, hfac, ← C.comp_assoc, ← A.comult_nat, C.comp_assoc]
    have h2 : C.comp (A.map ρ) ρ = colim.desc cCoact2 := by
      apply colim.uniq cCoact2
      intro i
      let Di : Comod A := D.obj i
      let ci : C.Hom Di.carrier c.pt := c.inj i
      have hfac : C.comp ρ ci = C.comp (A.map ci) Di.coact := hρ_fac i
      change C.comp (C.comp (A.map ρ) ρ) ci =
        C.comp (A.map (A.map ci)) (C.comp (A.comult Di.carrier) Di.coact)
      rw [C.comp_assoc, hfac, ← C.comp_assoc, ← A.map_comp, hfac, A.map_comp,
        C.comp_assoc, ← Di.coassoc_law]
    exact h1.trans h2.symm
  let M : Comod A := { carrier := c.pt, coact := ρ, counit_law := hcounit, coassoc_law := hcoassoc }
  let cLift : Cocone D :=
    { pt := M
      inj := fun i => { hom := c.inj i, comm := (hρ_fac i).symm }
      compat := fun h => by
        dsimp [ComodCat]
        congr 1
        exact c.compat h }
  refine ⟨M, cLift, rfl, ⟨{
    desc := fun c' =>
      { hom := colim.desc (forgetCocone A c')
        comm := by
          let P : Comod A := c'.pt
          let d : C.Hom c.pt P.carrier := colim.desc (forgetCocone A c')
          let cTgt : Cocone (forgetDiagram A D) :=
            { pt := A.obj P.carrier
              inj := fun i => C.comp (A.map (c'.inj i).hom) (D.obj i).coact
              compat := fun {i j} h => by
                let Di : Comod A := D.obj i
                let Dj : Comod A := D.obj j
                let f : ComodHom Di Dj := D.map h
                let c'j : ComodHom Dj P := c'.inj j
                have hcomp : C.comp c'j.hom f.hom = (c'.inj i).hom :=
                  congrArg ComodHom.hom (c'.compat h)
                change C.comp (C.comp (A.map c'j.hom) Dj.coact) f.hom =
                  C.comp (A.map (c'.inj i).hom) Di.coact
                rw [C.comp_assoc, ← f.comm, ← C.comp_assoc, ← A.map_comp, hcomp] }
          have h1 : C.comp (A.map d) ρ = colim.desc cTgt := by
            apply colim.uniq cTgt
            intro i
            let Di : Comod A := D.obj i
            let ci : C.Hom Di.carrier c.pt := c.inj i
            have hfac : C.comp ρ ci = C.comp (A.map ci) Di.coact := hρ_fac i
            have hdfac : C.comp d ci = (c'.inj i).hom := colim.fac (forgetCocone A c') i
            change C.comp (C.comp (A.map d) ρ) ci = C.comp (A.map (c'.inj i).hom) Di.coact
            rw [C.comp_assoc, hfac, ← C.comp_assoc, ← A.map_comp, hdfac]
          have h2 : C.comp P.coact d = colim.desc cTgt := by
            apply colim.uniq cTgt
            intro i
            let Di : Comod A := D.obj i
            let ci : C.Hom Di.carrier c.pt := c.inj i
            let c'i : ComodHom Di P := c'.inj i
            have hdfac : C.comp d ci = c'i.hom := colim.fac (forgetCocone A c') i
            change C.comp (C.comp P.coact d) ci = C.comp (A.map c'i.hom) Di.coact
            rw [C.comp_assoc, hdfac]
            exact c'i.comm.symm
          exact h1.trans h2.symm }
    fac := fun c' i => by
      dsimp [ComodCat, cLift]
      cases h : c'.inj i with
      | mk hom comm =>
        congr 1
        have hf := colim.fac (forgetCocone A c') i
        dsimp [forgetCocone] at hf
        rw [h] at hf
        exact hf
    uniq := fun c' u hu => by
      cases u with
      | mk uhom ucomm =>
        change ComodHom.mk uhom ucomm = ComodHom.mk (colim.desc (forgetCocone A c')) _
        congr 1
        apply colim.uniq (forgetCocone A c') uhom
        intro i
        exact congrArg ComodHom.hom (hu i)
  }⟩⟩

private lemma compact_iff {C : Cat.{u}} (A : Comonad C)
    (hA : PreservesDirectedColimits A) (M : Comod A) :
    IsCompact (ComodCat A) M ↔ IsCompact C M.carrier := by
  constructor
  · intro hM I D c hc
    have hFc := cofree_preserves_colimit A hA hc
    rcases hM hFc with ⟨hex, huniq⟩
    constructor
    · intro f
      rcases hex (adjInv A f) with ⟨i, g, hg⟩
      refine ⟨i, adjTo A g, ?_⟩
      rw [← adjTo_nat A (c.inj i) g]
      exact (congrArg (adjTo A) hg).trans (adjTo_adjInv A f)
    · intro i g₁ g₂ heq
      let f₁ : ComodHom M (cofreeComod A c.pt) :=
        (ComodCat A).comp (cofreeMap A (c.inj i)) (adjInv A g₁)
      let f₂ : ComodHom M (cofreeComod A c.pt) :=
        (ComodCat A).comp (cofreeMap A (c.inj i)) (adjInv A g₂)
      have heq' : f₁ = f₂ := by
        rw [← adjInv_adjTo A f₁, ← adjInv_adjTo A f₂]
        congr 1
        dsimp only [f₁, f₂]
        rw [adjTo_nat, adjTo_nat, adjTo_adjInv, adjTo_adjInv, heq]
      rcases huniq i (adjInv A g₁) (adjInv A g₂) heq' with ⟨j, h, hj⟩
      refine ⟨j, h, ?_⟩
      have hj' := congrArg (adjTo A) hj
      change adjTo A ((ComodCat A).comp (cofreeMap A (D.map h)) (adjInv A g₁)) =
        adjTo A ((ComodCat A).comp (cofreeMap A (D.map h)) (adjInv A g₂)) at hj'
      rw [adjTo_nat, adjTo_nat, adjTo_adjInv, adjTo_adjInv] at hj'
      exact hj'
  · intro hM I D c hc
    have hUc := forget_preserves_colimit A hc
    have hAUc := hA hUc
    rcases hM hUc with ⟨hexU, huniqU⟩
    rcases hM hAUc with ⟨_, huniqAU⟩
    constructor
    · intro f
      rcases hexU f.hom with ⟨i, g₀, hg⟩
      let g : C.Hom M.carrier (D.obj i).carrier := g₀
      let ci : ComodHom (D.obj i) c.pt := c.inj i
      let f' : ComodHom M c.pt := f
      have hg' : C.comp ci.hom g = f'.hom := hg
      let k₁ : C.Hom M.carrier (A.obj (D.obj i).carrier) := C.comp (A.map g) M.coact
      let k₂ : C.Hom M.carrier (A.obj (D.obj i).carrier) := C.comp (D.obj i).coact g
      have hagree : C.comp ((mapCoconeComonad A (forgetCocone A c)).inj i) k₁ =
          C.comp ((mapCoconeComonad A (forgetCocone A c)).inj i) k₂ := by
        change C.comp (A.map ci.hom) (C.comp (A.map g) M.coact) =
          C.comp (A.map ci.hom) (C.comp (D.obj i).coact g)
        rw [← C.comp_assoc, ← A.map_comp, hg', f'.comm, ← hg', ← C.comp_assoc,
          ← ci.comm, C.comp_assoc]
      rcases huniqAU i k₁ k₂ hagree with ⟨j, h, hj⟩
      dsimp [mapDiagramComonad, forgetDiagram, k₁, k₂] at hj
      let g' : ComodHom M (D.obj j) :=
        { hom := C.comp (D.map h).hom g
          comm := by
            have h1 : A.map (C.comp (D.map h).hom g) = C.comp (A.map (D.map h).hom) (A.map g) :=
              A.map_comp (D.map h).hom g
            rw [h1, C.comp_assoc, hj, ← C.comp_assoc, (D.map h).comm, C.comp_assoc] }
      refine ⟨j, g', ?_⟩
      have hhom : C.comp (c.inj j).hom (C.comp (D.map h).hom g) = f.hom := by
        have hcomp : C.comp (c.inj j).hom (D.map h).hom = (c.inj i).hom :=
          congrArg ComodHom.hom (c.compat h)
        rw [← C.comp_assoc, hcomp]
        exact hg
      cases f with
      | mk fhom fcomm =>
        change ComodHom.mk (C.comp (c.inj j).hom (C.comp (D.map h).hom g)) _ =
          ComodHom.mk fhom fcomm
        congr 1
    · intro i g₁ g₂ heq
      have heqU : C.comp ((forgetCocone A c).inj i) g₁.hom =
          C.comp ((forgetCocone A c).inj i) g₂.hom :=
        congrArg ComodHom.hom heq
      rcases huniqU i g₁.hom g₂.hom heqU with ⟨j, h, hj⟩
      refine ⟨j, h, ?_⟩
      dsimp [ComodCat]
      congr 1

-- ============================================================================
-- Part 4: Concrete contrast in TypeCat (Bool vs Nat product comonads)
-- ============================================================================

private lemma prodComonad_preserves (S : Type 0) :
    PreservesDirectedColimits (prodComonad S) := by
  intro I D c hc
  rcases hc with ⟨colim⟩
  refine ⟨{
    desc := fun c' p =>
      let cS : Cocone D :=
        { pt := c'.pt
          inj := fun i x => c'.inj i (x, p.2)
          compat := fun h => by
            funext x
            exact congrFun (c'.compat h) (x, p.2) }
      colim.desc cS p.1
    fac := fun c' i => by
      funext p
      let cS : Cocone D :=
        { pt := c'.pt
          inj := fun j x => c'.inj j (x, p.2)
          compat := fun h => by
            funext x
            exact congrFun (c'.compat h) (x, p.2) }
      exact congrFun (colim.fac cS i) p.1
    uniq := fun c' u hu => by
      funext p
      let cS : Cocone D :=
        { pt := c'.pt
          inj := fun j x => c'.inj j (x, p.2)
          compat := fun h => by
            funext x
            exact congrFun (c'.compat h) (x, p.2) }
      have h1 : (fun x => u (x, p.2)) = colim.desc cS := by
        apply colim.uniq cS
        intro i
        funext x
        exact congrFun (hu i) (x, p.2)
      exact congrFun h1 p.1
  }⟩

-- Explicit directed colimit in TypeCat via Quotient
private def dirRel {I : DirectedPoset.{0}} (D : Diagram I TypeCat)
    (a b : Sigma (fun i : I.Idx => D.obj i)) : Prop :=
  ∃ (k : I.Idx) (h₁ : I.le a.1 k) (h₂ : I.le b.1 k), D.map h₁ a.2 = D.map h₂ b.2

private lemma dirRel_refl {I : DirectedPoset.{0}} (D : Diagram I TypeCat)
    (a : Sigma (fun i : I.Idx => D.obj i)) : dirRel D a a :=
  ⟨a.1, I.refl a.1, I.refl a.1, rfl⟩

private lemma dirRel_symm {I : DirectedPoset.{0}} (D : Diagram I TypeCat)
    {a b : Sigma (fun i : I.Idx => D.obj i)} (h : dirRel D a b) : dirRel D b a := by
  rcases h with ⟨k, h₁, h₂, heq⟩
  exact ⟨k, h₂, h₁, heq.symm⟩

private lemma dirRel_trans {I : DirectedPoset.{0}} (D : Diagram I TypeCat)
    {a b c : Sigma (fun i : I.Idx => D.obj i)} (h1 : dirRel D a b) (h2 : dirRel D b c) :
    dirRel D a c := by
  rcases h1 with ⟨k₁, ha₁, hb₁, heq₁⟩
  rcases h2 with ⟨k₂, hb₂, hc₂, heq₂⟩
  rcases I.directed k₁ k₂ with ⟨k, hk₁, hk₂⟩
  refine ⟨k, I.trans ha₁ hk₁, I.trans hc₂ hk₂, ?_⟩
  have hm1 : D.map (I.trans ha₁ hk₁) a.2 = D.map hk₁ (D.map ha₁ a.2) :=
    congrFun (D.map_trans ha₁ hk₁) a.2
  have hm2 : D.map (I.trans hc₂ hk₂) c.2 = D.map hk₂ (D.map hc₂ c.2) :=
    congrFun (D.map_trans hc₂ hk₂) c.2
  have hm3 : D.map hk₁ (D.map hb₁ b.2) = D.map (I.trans hb₁ hk₁) b.2 :=
    (congrFun (D.map_trans hb₁ hk₁) b.2).symm
  have hm4 : D.map hk₂ (D.map hb₂ b.2) = D.map (I.trans hb₂ hk₂) b.2 :=
    (congrFun (D.map_trans hb₂ hk₂) b.2).symm
  rw [hm1, heq₁, hm3, hm2, ← heq₂, hm4]

private def dirSetoid {I : DirectedPoset.{0}} (D : Diagram I TypeCat) :
    Setoid (Sigma (fun i : I.Idx => D.obj i)) where
  r := dirRel D
  iseqv := ⟨dirRel_refl D, dirRel_symm D, dirRel_trans D⟩

private lemma typeCat_colimit_surj_inj {I : DirectedPoset.{0}} {D : Diagram I TypeCat}
    {c : Cocone D} (hc : Nonempty (IsColimit D c)) :
    (∀ y : c.pt, ∃ (i : I.Idx) (a : D.obj i), c.inj i a = y) ∧
    (∀ (i : I.Idx) (a b : D.obj i), c.inj i a = c.inj i b →
      ∃ (j : I.Idx) (h : I.le i j), D.map h a = D.map h b) := by
  rcases hc with ⟨colim⟩
  let Q := Quotient (dirSetoid D)
  let cQ : Cocone D :=
    { pt := Q
      inj := fun i a => Quotient.mk (dirSetoid D) ⟨i, a⟩
      compat := fun h => by
        funext a
        apply Quotient.sound
        refine ⟨_, I.refl _, h, ?_⟩
        exact congrFun (D.map_refl _) _ }
  let toQ : c.pt → Q := colim.desc cQ
  let fromQ : Q → c.pt :=
    Quotient.lift (fun p => c.inj p.1 p.2) (fun a b hab => by
      rcases hab with ⟨k, h₁, h₂, heq⟩
      have c1 : c.inj k (D.map h₁ a.2) = c.inj a.1 a.2 := congrFun (c.compat h₁) a.2
      have c2 : c.inj k (D.map h₂ b.2) = c.inj b.1 b.2 := congrFun (c.compat h₂) b.2
      rw [← c1, ← c2, heq])
  have hfrom_to : ∀ y : c.pt, fromQ (toQ y) = y := by
    have hcomp : (fun y => fromQ (toQ y)) = colim.desc c := by
      apply colim.uniq c
      intro i; funext a
      have hf : toQ (c.inj i a) = cQ.inj i a := congrFun (colim.fac cQ i) a
      change fromQ (toQ (c.inj i a)) = c.inj i a
      rw [hf]
      rfl
    have hid : (fun y : c.pt => y) = colim.desc c := by
      apply colim.uniq c
      intro i; rfl
    intro y
    exact congrFun (hcomp.trans hid.symm) y
  constructor
  · intro y
    rcases Quotient.exists_rep (toQ y) with ⟨⟨i, a⟩, hrep⟩
    refine ⟨i, a, ?_⟩
    have h1 := hfrom_to y
    rw [← hrep] at h1
    exact h1
  · intro i a b heq
    have hq : toQ (c.inj i a) = toQ (c.inj i b) := congrArg toQ heq
    have hfa : toQ (c.inj i a) = Quotient.mk (dirSetoid D) ⟨i, a⟩ := congrFun (colim.fac cQ i) a
    have hfb : toQ (c.inj i b) = Quotient.mk (dirSetoid D) ⟨i, b⟩ := congrFun (colim.fac cQ i) b
    rw [hfa, hfb] at hq
    rcases Quotient.exact hq with ⟨k, h₁, h₂, hk⟩
    exact ⟨k, h₁, hk⟩

private lemma punit_compact : IsCompact TypeCat PUnit := by
  intro I D c hc
  rcases typeCat_colimit_surj_inj hc with ⟨hsurj, hinj⟩
  constructor
  · intro f
    rcases hsurj (f PUnit.unit) with ⟨i, a, ha⟩
    refine ⟨i, fun _ => a, ?_⟩
    funext x; cases x; exact ha
  · intro i g₁ g₂ heq
    rcases hinj i (g₁ PUnit.unit) (g₂ PUnit.unit) (congrFun heq PUnit.unit) with ⟨j, h, hj⟩
    refine ⟨j, h, ?_⟩
    funext x; cases x; exact hj

private lemma punit_bool_compact : IsCompact TypeCat (PUnit × Bool) := by
  intro I D c hc
  rcases typeCat_colimit_surj_inj hc with ⟨hsurj, hinj⟩
  constructor
  · intro f
    rcases hsurj (f (PUnit.unit, false)) with ⟨i₀, a₀, ha₀⟩
    rcases hsurj (f (PUnit.unit, true)) with ⟨i₁, a₁, ha₁⟩
    rcases I.directed i₀ i₁ with ⟨k, hk₀, hk₁⟩
    refine ⟨k, fun p => match p.2 with | false => D.map hk₀ a₀ | true => D.map hk₁ a₁, ?_⟩
    funext p
    rcases p with ⟨u, b⟩; cases u; cases b
    · exact (congrFun (c.compat hk₀) a₀).trans ha₀
    · exact (congrFun (c.compat hk₁) a₁).trans ha₁
  · intro i g₁ g₂ heq
    rcases hinj i (g₁ (PUnit.unit, false)) (g₂ (PUnit.unit, false))
      (congrFun heq (PUnit.unit, false)) with ⟨j₀, hj₀, heq₀⟩
    rcases hinj i (g₁ (PUnit.unit, true)) (g₂ (PUnit.unit, true))
      (congrFun heq (PUnit.unit, true)) with ⟨j₁, hj₁, heq₁⟩
    rcases I.directed j₀ j₁ with ⟨k, hk₀, hk₁⟩
    refine ⟨k, I.trans hj₀ hk₀, ?_⟩
    funext p
    rcases p with ⟨u, b⟩; cases u; cases b
    · have h1 := congrFun (D.map_trans hj₀ hk₀) (g₁ (PUnit.unit, false))
      have h2 := congrFun (D.map_trans hj₀ hk₀) (g₂ (PUnit.unit, false))
      dsimp [TypeCat] at h1 h2 ⊢
      rw [h1, h2, heq₀]
    · have h1 := congrFun (D.map_trans hj₁ hk₁) (g₁ (PUnit.unit, true))
      have h2 := congrFun (D.map_trans hj₁ hk₁) (g₂ (PUnit.unit, true))
      dsimp [TypeCat] at h1 h2 ⊢
      rw [h1, h2, heq₁]

private lemma not_punit_nat_compact : ¬ IsCompact TypeCat (PUnit × Nat) := by
  intro hcomp
  let INat : DirectedPoset.{0} :=
    { Idx := Nat
      le := fun m n => m ≤ n
      base := 0
      refl := Nat.le_refl
      trans := Nat.le_trans
      directed := fun m n => ⟨max m n, Nat.le_max_left m n, Nat.le_max_right m n⟩ }
  let DNat : Diagram INat TypeCat :=
    { obj := fun n => { k : Nat // k < n }
      map := fun h x => ⟨x.1, Nat.lt_of_lt_of_le x.2 h⟩
      map_refl := fun _ => rfl
      map_trans := fun _ _ => rfl }
  let cNat : Cocone DNat :=
    { pt := Nat
      inj := fun _ x => x.1
      compat := fun _ => rfl }
  have hcNat : Nonempty (IsColimit DNat cNat) := ⟨{
    desc := fun c' k => c'.inj (k + 1) ⟨k, Nat.lt_succ_self k⟩
    fac := fun c' n => by
      funext x
      have hle : x.1 + 1 ≤ n := x.2
      exact (congrFun (c'.compat hle) ⟨x.1, Nat.lt_succ_self x.1⟩).symm
    uniq := fun c' u hu => by
      funext k
      exact congrFun (hu (k + 1)) ⟨k, Nat.lt_succ_self k⟩
  }⟩
  rcases (hcomp hcNat).1 (fun p => p.2) with ⟨n, g, hg⟩
  have hlt : (g (PUnit.unit, n)).1 < n := (g (PUnit.unit, n)).2
  have heq : (g (PUnit.unit, n)).1 = n := congrFun hg (PUnit.unit, n)
  rw [heq] at hlt
  exact Nat.lt_irrefl n hlt

lemma main_proof : type_of% @OMA.S_mo_323123.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro C A
    exact ⟨@adjTo C A, @adjInv C A, @adjInv_adjTo C A, @adjTo_adjInv C A, @adjTo_nat C A⟩
  · intro C A I D c hc
    exact forget_preserves_colimit A hc
  · intro C A hA
    exact ⟨fun hc => cofree_preserves_colimit A hA hc,
      fun D c hc => forget_creates_colimit A hA D c hc,
      fun M => compact_iff A hA M⟩
  · intro C A hA hAc X hX
    exact (compact_iff A hA (cofreeComod A X)).mpr (hAc X hX)
  · refine ⟨prodComonad_preserves Bool, prodComonad_preserves Nat, punit_compact, ?_, ?_⟩
    · exact (compact_iff (prodComonad Bool) (prodComonad_preserves Bool)
        (cofreeComod (prodComonad Bool) PUnit)).mpr punit_bool_compact
    · intro h
      exact not_punit_nat_compact
        ((compact_iff (prodComonad Nat) (prodComonad_preserves Nat)
          (cofreeComod (prodComonad Nat) PUnit)).mp h)

end OMA_mo_323123

theorem OMA.solution : type_of% @OMA.S_mo_323123.main :=
  OMA_mo_323123.main_proof
