import OMAStatements.S_mo_421860

namespace OMA.S_mo_421860

-- ============================================================================
-- Section 1: Topos Collapse Characterization for Pointed Categories
-- ============================================================================

private lemma pointed_connective (C : PointedCat) (S : AutoEquiv C.toCat) (T : TStructure C S) :
    IsPointed (ConnectiveCat T) := by
  refine ⟨⟨C.zero, T.zero_conn⟩, ?_, ?_⟩
  · intro X
    exact ⟨C.fromZero X.1, fun g => C.fromZero_uniq g⟩
  · intro X
    exact ⟨C.toZero X.1, fun g => C.toZero_uniq g⟩

private lemma trivial_has_strict_initial {D : Cat} (h : IsTrivialCat D) :
    HasStrictInitial D := by
  obtain ⟨⟨I, _⟩, hall⟩ := h
  refine ⟨I, ?_, ?_⟩
  · intro X
    obtain ⟨f, _, huniq⟩ := hall I X
    exact ⟨f, huniq⟩
  · intro X f
    obtain ⟨g, hgis, huniq⟩ := hall X I
    rw [huniq f]
    exact hgis

private lemma trivial_has_universal_initial {D : Cat} (h : IsTrivialCat D) :
    HasUniversalInitial D := by
  obtain ⟨⟨I, _⟩, hall⟩ := h
  refine ⟨I, ?_, ?_⟩
  · intro X
    obtain ⟨f, _, huniq⟩ := hall I X
    exact ⟨f, huniq⟩
  · intro _ _ P _ _ _ _ _ X
    obtain ⟨f, _, huniq⟩ := hall P X
    exact ⟨f, huniq⟩

private lemma trivial_is_cartesian_closed {D : Cat} (h : IsTrivialCat D) :
    IsCartesianClosed D := by
  obtain ⟨_, hall⟩ := h
  have hbp : ∀ (P X Y : D.Obj) (π₁ : D.Hom P X) (π₂ : D.Hom P Y), IsBinaryProduct π₁ π₂ := by
    intro P X Y π₁ π₂ W u v
    obtain ⟨k, _, huniq⟩ := hall W P
    refine ⟨k, ?_, ?_, fun k' _ _ => huniq k'⟩
    · obtain ⟨f, _, hf⟩ := hall W X
      exact (hf _).trans (hf _).symm
    · obtain ⟨f, _, hf⟩ := hall W Y
      exact (hf _).trans (hf _).symm
  constructor
  · intro X Y
    obtain ⟨π₁, _, _⟩ := hall X X
    obtain ⟨π₂, _, _⟩ := hall X Y
    exact ⟨X, π₁, π₂, hbp X X Y π₁ π₂⟩
  · intro X Y
    obtain ⟨π₁, _, _⟩ := hall Y Y
    obtain ⟨π₂, _, _⟩ := hall Y X
    obtain ⟨ev, _, _⟩ := hall Y Y
    refine ⟨Y, Y, π₁, π₂, ev, hbp Y Y X π₁ π₂, ?_⟩
    intro A AX q₁ q₂ f _
    obtain ⟨g, _, hguniq⟩ := hall A Y
    refine ⟨g, ?_, fun g' _ => hguniq g'⟩
    intro pair _ _
    obtain ⟨m, _, hm⟩ := hall AX Y
    exact (hm _).trans (hm _).symm

private lemma strict_initial_implies_trivial {D : Cat} (hpt : IsPointed D)
    (hstr : HasStrictInitial D) : IsTrivialCat D := by
  obtain ⟨Z, hZinit, hZterm⟩ := hpt
  obtain ⟨I, hIinit, hIstr⟩ := hstr
  refine ⟨⟨Z, trivial⟩, ?_⟩
  have hZI : ∃ e : D.Hom Z I, IsIso e := by
    obtain ⟨e, _⟩ := hZinit I
    exact ⟨e, hIstr Z e⟩
  obtain ⟨e, eInv, heL, heR⟩ := hZI
  have hallIso : ∀ X : D.Obj, ∃ f : D.Hom X Z, IsIso f := by
    intro X
    obtain ⟨t, _⟩ := hZterm X
    have hcompIso : IsIso (D.comp e t) := hIstr X (D.comp e t)
    obtain ⟨g, hgL, hgR⟩ := hcompIso
    refine ⟨t, D.comp g e, ?_, ?_⟩
    · rw [D.comp_assoc]; exact hgL
    · obtain ⟨u, hu⟩ := hZterm Z
      exact (hu _).trans (hu _).symm
  intro X Y
  obtain ⟨fX, gX, hfXL, hfXR⟩ := hallIso X
  obtain ⟨fY, gY, hfYL, hfYR⟩ := hallIso Y
  refine ⟨D.comp gY fX, ⟨D.comp gX fY, ?_, ?_⟩, ?_⟩
  · rw [D.comp_assoc, ← D.comp_assoc fY gY fX, hfYR, D.id_comp, hfXL]
  · rw [D.comp_assoc, ← D.comp_assoc fX gX fY, hfXR, D.id_comp, hfYL]
  · intro k
    have h1 : D.comp fY k = fX := by
      obtain ⟨u, hu⟩ := hZterm X
      exact (hu _).trans (hu _).symm
    calc k = D.comp (D.id Y) k := (D.id_comp k).symm
      _ = D.comp (D.comp gY fY) k := by rw [hfYL]
      _ = D.comp gY (D.comp fY k) := D.comp_assoc gY fY k
      _ = D.comp gY fX := by rw [h1]

private lemma universal_initial_implies_trivial {D : Cat} (hpt : IsPointed D)
    (huniv : HasUniversalInitial D) : IsTrivialCat D := by
  obtain ⟨Z, hZinit, hZterm⟩ := hpt
  obtain ⟨I, hIinit, hIpb⟩ := huniv
  obtain ⟨e, _⟩ := hZinit I
  obtain ⟨eInv, _⟩ := hIinit Z
  have heL : D.comp eInv e = D.id Z := by
    obtain ⟨u, hu⟩ := hZinit Z; exact (hu _).trans (hu _).symm
  have heR : D.comp e eInv = D.id I := by
    obtain ⟨u, hu⟩ := hIinit I; exact (hu _).trans (hu _).symm
  have hallInit : ∀ X : D.Obj, IsInitial D X := by
    intro X
    obtain ⟨t, ht⟩ := hZterm X
    have hpb : IsPullback (D.id X) (D.comp e t) t eInv := by
      refine ⟨?_, ?_⟩
      · rw [D.comp_id, ← D.comp_assoc, heL, D.id_comp]
      · intro W u v _
        refine ⟨u, D.id_comp u, ?_, fun h' h1 _ => (D.id_comp h').symm.trans h1⟩
        have htv : D.comp eInv v = D.comp t u := by
          obtain ⟨q, hq⟩ := hZterm W; exact (hq _).trans (hq _).symm
        calc D.comp (D.comp e t) u = D.comp e (D.comp t u) := D.comp_assoc e t u
          _ = D.comp e (D.comp eInv v) := by rw [htv]
          _ = D.comp (D.comp e eInv) v := (D.comp_assoc e eInv v).symm
          _ = D.comp (D.id I) v := by rw [heR]
          _ = v := D.id_comp v
    exact hIpb X Z X t eInv (D.id X) (D.comp e t) hpb
  refine ⟨⟨Z, trivial⟩, ?_⟩
  intro X Y
  obtain ⟨f, hf⟩ := hallInit X Y
  obtain ⟨g, _⟩ := hallInit Y X
  refine ⟨f, ⟨g, ?_, ?_⟩, hf⟩
  · obtain ⟨u, hu⟩ := hallInit X X; exact (hu _).trans (hu _).symm
  · obtain ⟨u, hu⟩ := hallInit Y Y; exact (hu _).trans (hu _).symm

private lemma cartesian_closed_implies_trivial {D : Cat} (hpt : IsPointed D)
    (hcc : IsCartesianClosed D) : IsTrivialCat D := by
  obtain ⟨Z, hZinit, hZterm⟩ := hpt
  obtain ⟨_, hexp⟩ := hcc
  have huniq : ∀ X Y : D.Obj, ∃ f : D.Hom X Y, ∀ g : D.Hom X Y, g = f := by
    intro X Y
    obtain ⟨E, EX, π₁, π₂, ev, hEX, huniv⟩ := hexp X Y
    obtain ⟨tX, htX⟩ := hZterm X
    have hZX : IsBinaryProduct tX (D.id X) := by
      intro W u v
      obtain ⟨tW, htW⟩ := hZterm W
      refine ⟨v, (htW _).trans (htW _).symm, D.id_comp v, fun h' _ h2 => (D.id_comp h').symm.trans h2⟩
    have huniqZ : ∀ f1 f2 : D.Hom X Y, f1 = f2 := by
      intro f1 f2
      obtain ⟨g1, hg1, _⟩ := huniv Z X tX (D.id X) f1 hZX
      obtain ⟨g2, hg2, _⟩ := huniv Z X tX (D.id X) f2 hZX
      have hgEq : g1 = g2 := by
        obtain ⟨u, hu⟩ := hZinit E; exact (hu _).trans (hu _).symm
      obtain ⟨pair, hp1, hp2, _⟩ := hEX X (D.comp g1 tX) (D.id X)
      have h1 := hg1 pair hp1 hp2
      rw [hgEq] at hp1
      have h2 := hg2 pair hp1 hp2
      exact h1.symm.trans h2
    obtain ⟨t, _⟩ := hZterm X
    obtain ⟨f, _⟩ := hZinit Y
    exact ⟨D.comp f t, fun g => huniqZ g _⟩
  refine ⟨⟨Z, trivial⟩, ?_⟩
  intro X Y
  obtain ⟨f, hf⟩ := huniq X Y
  obtain ⟨g, _⟩ := huniq Y X
  refine ⟨f, ⟨g, ?_, ?_⟩, hf⟩
  · obtain ⟨u, hu⟩ := huniq X X; exact (hu _).trans (hu _).symm
  · obtain ⟨u, hu⟩ := huniq Y Y; exact (hu _).trans (hu _).symm

private lemma topos_collapse (C : PointedCat) (S : AutoEquiv C.toCat) (T : TStructure C S) :
    IsPointed (ConnectiveCat T) ∧
    (HasUniversalInitial (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) ∧
    (HasStrictInitial (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) ∧
    (IsCartesianClosed (ConnectiveCat T) ↔ IsTrivialCat (ConnectiveCat T)) := by
  have hpt := pointed_connective C S T
  exact ⟨hpt,
    ⟨universal_initial_implies_trivial hpt, trivial_has_universal_initial⟩,
    ⟨strict_initial_implies_trivial hpt, trivial_has_strict_initial⟩,
    ⟨cartesian_closed_implies_trivial hpt, trivial_is_cartesian_closed⟩⟩

-- ============================================================================
-- Section 2: Prestable Structure & Sequential Colimits
-- ============================================================================

private lemma zeroMor_comp {C : PointedCat} {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (C.zeroMor Y Z) f = C.zeroMor X Z := by
  unfold PointedCat.zeroMor
  rw [C.comp_assoc, C.toZero_uniq (C.comp (C.toZero Y) f)]

private lemma comp_zeroMor {C : PointedCat} {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (C.zeroMor X Y) = C.zeroMor X Z := by
  unfold PointedCat.zeroMor
  rw [← C.comp_assoc, C.fromZero_uniq (C.comp g (C.fromZero Y))]

private lemma autoEquiv_mapG_faithful {C : Cat} (S : AutoEquiv C) {X Y : C.Obj}
    (f g : C.Hom X Y) (h : S.mapG f = S.mapG g) : f = g := by
  have h1 : C.comp f (S.counit X).hom = C.comp g (S.counit X).hom := by
    rw [S.counit_nat f, S.counit_nat g, h]
  have h2 := congrArg (fun k => C.comp k (S.counit X).inv) h1
  rw [C.comp_assoc, C.comp_assoc, (S.counit X).hom_inv, C.comp_id, C.comp_id] at h2
  exact h2

private lemma autoEquiv_mapF_ff {C : Cat} (S : AutoEquiv C) (X Y : C.Obj) :
    (∀ f g : C.Hom X Y, S.mapF f = S.mapF g → f = g) ∧
    (∀ h : C.Hom (S.F X) (S.F Y), ∃ f : C.Hom X Y, S.mapF f = h) := by
  constructor
  · intro f g h
    have h1 : C.comp (S.unit Y).hom f = C.comp (S.unit Y).hom g := by
      rw [S.unit_nat f, S.unit_nat g, h]
    have h2 := congrArg (C.comp (S.unit Y).inv) h1
    rw [← C.comp_assoc, ← C.comp_assoc, (S.unit Y).inv_hom, C.id_comp, C.id_comp] at h2
    exact h2
  · intro h
    let f : C.Hom X Y := C.comp (S.unit Y).inv (C.comp (S.mapG h) (S.unit X).hom)
    refine ⟨f, ?_⟩
    apply autoEquiv_mapG_faithful S
    have h1 : C.comp (S.mapG (S.mapF f)) (S.unit X).hom = C.comp (S.mapG h) (S.unit X).hom := by
      rw [← S.unit_nat f]
      dsimp [f]
      rw [← C.comp_assoc, (S.unit Y).hom_inv, C.id_comp]
    have h2 := congrArg (fun k => C.comp k (S.unit X).inv) h1
    rw [C.comp_assoc, C.comp_assoc, (S.unit X).hom_inv, C.comp_id, C.comp_id] at h2
    exact h2

private lemma conn_closed_seqColimit {C : PointedCat} {S : AutoEquiv C.toCat}
    (T : TStructure C S) (D : SeqDiag C.toCat) (L : C.Obj) (c : SeqCocone D L)
    (hconn : ∀ n : Nat, T.isConn (D.obj n)) (hcol : IsSeqColimit c) : T.isConn L := by
  obtain ⟨A, B, i, p, hAconn, hBtrunc, _, _, hpuniv, hzeroIso⟩ := T.trunc_decomp L
  have hpzero : p = C.zeroMor L (S.G B) := by
    let d : SeqCocone D (S.G B) :=
      { leg := fun n => C.zeroMor (D.obj n) (S.G B)
        comm := fun n => zeroMor_comp (D.step n) }
    obtain ⟨u, _, hu⟩ := hcol (S.G B) d
    have h1 : p = u := hu p (fun n => T.orthog (D.obj n) B (hconn n) hBtrunc (C.comp p (c.leg n)))
    have h2 : C.zeroMor L (S.G B) = u := hu (C.zeroMor L (S.G B)) (fun n => zeroMor_comp (c.leg n))
    exact h1.trans h2.symm
  have hBzero : IsZero C.toCat (S.G B) := by
    have hid_zero : C.id (S.G B) = C.zeroMor (S.G B) (S.G B) := by
      obtain ⟨h, _, hh⟩ := hpuniv B hBtrunc p
      have h1 : C.id (S.G B) = h := hh (C.id (S.G B)) (C.id_comp p)
      have h2 : C.zeroMor (S.G B) (S.G B) = h := hh (C.zeroMor (S.G B) (S.G B))
        (by rw [zeroMor_comp, hpzero])
      exact h1.trans h2.symm
    constructor
    · intro W
      refine ⟨C.zeroMor (S.G B) W, fun g => ?_⟩
      calc g = C.comp g (C.id (S.G B)) := (C.comp_id g).symm
        _ = C.comp g (C.zeroMor (S.G B) (S.G B)) := by rw [hid_zero]
        _ = C.zeroMor (S.G B) W := comp_zeroMor g
    · intro W
      refine ⟨C.zeroMor W (S.G B), fun g => ?_⟩
      calc g = C.comp (C.id (S.G B)) g := (C.id_comp g).symm
        _ = C.comp (C.zeroMor (S.G B) (S.G B)) g := by rw [hid_zero]
        _ = C.zeroMor W (S.G B) := zeroMor_comp g
  obtain ⟨iInv, hiL, hiR⟩ := hzeroIso hBzero
  exact T.conn_iso ⟨i, iInv, hiL, hiR⟩ hAconn

private lemma autoEquiv_preserves_seqColimit' {C : Cat} (S : AutoEquiv C)
    (D : SeqDiag C) (L : C.Obj) (c : SeqCocone D L) (hcol : IsSeqColimit c) :
    let FD : SeqDiag C := { obj := fun n => S.F (D.obj n), step := fun n => S.mapF (D.step n) }
    let Fc : SeqCocone FD (S.F L) :=
      { leg := fun n => S.mapF (c.leg n)
        comm := fun n => by rw [← S.mapF_comp, c.comm n] }
    IsSeqColimit Fc := by
  intro FD Fc M d
  -- Factor `d.leg n : S.F (D.obj n) → M` through `S.F (S.G M) ≅ M` via `S.counit M`
  have hlift : ∀ n : Nat, ∃ k : C.Hom (D.obj n) (S.G M),
      S.mapF k = C.comp (S.counit M).inv (d.leg n) := fun n =>
    (autoEquiv_mapF_ff S (D.obj n) (S.G M)).2 (C.comp (S.counit M).inv (d.leg n))
  let k : ∀ n : Nat, C.Hom (D.obj n) (S.G M) := fun n =>
    C.comp (S.unit (S.G M)).inv (C.comp (S.mapG (C.comp (S.counit M).inv (d.leg n))) (S.unit (D.obj n)).hom)
  have hk_map : ∀ n : Nat, S.mapF (k n) = C.comp (S.counit M).inv (d.leg n) := by
    intro n
    apply autoEquiv_mapG_faithful S
    have h1 : C.comp (S.mapG (S.mapF (k n))) (S.unit (D.obj n)).hom =
        C.comp (S.mapG (C.comp (S.counit M).inv (d.leg n))) (S.unit (D.obj n)).hom := by
      rw [← S.unit_nat (k n)]
      dsimp [k]
      rw [← C.comp_assoc, (S.unit (S.G M)).hom_inv, C.id_comp]
    have h2 := congrArg (fun m => C.comp m (S.unit (D.obj n)).inv) h1
    rw [C.comp_assoc, C.comp_assoc, (S.unit (D.obj n)).hom_inv, C.comp_id, C.comp_id] at h2
    exact h2
  let Gd : SeqCocone D (S.G M) :=
    { leg := k
      comm := fun n => by
        apply (autoEquiv_mapF_ff S (D.obj n) (S.G M)).1
        rw [S.mapF_comp, hk_map (n + 1), hk_map n, C.comp_assoc, d.comm n] }
  obtain ⟨v, hvleg, hvuniq⟩ := hcol (S.G M) Gd
  let u : C.Hom (S.F L) M := C.comp (S.counit M).hom (S.mapF v)
  refine ⟨u, ?_, ?_⟩
  · intro n
    dsimp [u, Fc]
    rw [C.comp_assoc, ← S.mapF_comp, hvleg n]
    dsimp [Gd]
    rw [hk_map n, ← C.comp_assoc, (S.counit M).hom_inv, C.id_comp]
  · intro u' hu'
    obtain ⟨v', hv'⟩ := (autoEquiv_mapF_ff S L (S.G M)).2 (C.comp (S.counit M).inv u')
    have hv'eq : v' = v := hvuniq v' (fun n => by
      apply (autoEquiv_mapF_ff S (D.obj n) (S.G M)).1
      rw [S.mapF_comp, hv', C.comp_assoc, hu' n]
      exact (hk_map n).symm)
    calc u' = C.comp (C.id M) u' := (C.id_comp u').symm
      _ = C.comp (C.comp (S.counit M).hom (S.counit M).inv) u' := by rw [(S.counit M).hom_inv]
      _ = C.comp (S.counit M).hom (C.comp (S.counit M).inv u') := C.comp_assoc _ _ _
      _ = C.comp (S.counit M).hom (S.mapF v') := by rw [hv']
      _ = u := by rw [hv'eq]

private lemma truncM1_preserves_seqColimit {C : PointedCat} {S : AutoEquiv C.toCat}
    (T : TStructure C S) (hcompat : SeqColimitCompatible T)
    (D DT : SeqDiag C.toCat) (p : SeqNat D DT)
    (L LT : C.Obj) (c : SeqCocone D L) (cT : SeqCocone DT LT)
    (pL : C.Hom L LT)
    (hp : ∀ n : Nat, IsTruncM1 T (D.obj n) (DT.obj n) (p.comp n))
    (hcol : IsSeqColimit c) (hcolT : IsSeqColimit cT)
    (hpL : ∀ n : Nat, C.comp pL (c.leg n) = C.comp (cT.leg n) (p.comp n)) :
    IsTruncM1 T L LT pL := by
  constructor
  · refine ⟨S.F LT, ?_, ⟨S.unit LT⟩⟩
    have hFcol := autoEquiv_preserves_seqColimit' S DT LT cT hcolT
    apply hcompat _ (S.F LT) _ _ hFcol
    intro n
    obtain ⟨⟨B, hBtrunc, ⟨isoB⟩⟩, _⟩ := hp n
    have hiso1 : Iso C.toCat (S.F (DT.obj n)) (S.F (S.G B)) :=
      { hom := S.mapF isoB.hom
        inv := S.mapF isoB.inv
        inv_hom := by rw [← S.mapF_comp, isoB.inv_hom, S.mapF_id]
        hom_inv := by rw [← S.mapF_comp, isoB.hom_inv, S.mapF_id] }
    have hiso2 : Iso C.toCat B (S.F (DT.obj n)) :=
      { hom := C.comp hiso1.inv (S.counit B).inv
        inv := C.comp (S.counit B).hom hiso1.hom
        inv_hom := by rw [C.comp_assoc, ← C.comp_assoc hiso1.hom hiso1.inv, hiso1.hom_inv,
          C.id_comp, (S.counit B).hom_inv]
        hom_inv := by rw [C.comp_assoc, ← C.comp_assoc (S.counit B).inv (S.counit B).hom,
          (S.counit B).inv_hom, C.id_comp, hiso1.inv_hom] }
    exact T.trunc_iso hiso2 hBtrunc
  · intro Z hZ f
    have hfac : ∀ n : Nat, ∃ h : C.Hom (DT.obj n) (S.G Z),
        C.comp h (p.comp n) = C.comp f (c.leg n) ∧
        ∀ h' : C.Hom (DT.obj n) (S.G Z), C.comp h' (p.comp n) = C.comp f (c.leg n) → h' = h :=
      fun n => (hp n).2 Z hZ (C.comp f (c.leg n))
    let hleg : ∀ n : Nat, C.Hom (DT.obj n) (S.G Z) := fun n => Classical.choose (hfac n)
    have hleg_eq : ∀ n : Nat, C.comp (hleg n) (p.comp n) = C.comp f (c.leg n) :=
      fun n => (Classical.choose_spec (hfac n)).1
    have hleg_uniq : ∀ n : Nat, ∀ h' : C.Hom (DT.obj n) (S.G Z),
        C.comp h' (p.comp n) = C.comp f (c.leg n) → h' = hleg n :=
      fun n => (Classical.choose_spec (hfac n)).2
    let dZ : SeqCocone DT (S.G Z) :=
      { leg := hleg
        comm := fun n => by
          apply hleg_uniq n
          rw [C.comp_assoc, p.nat n, ← C.comp_assoc, hleg_eq (n + 1), C.comp_assoc, c.comm n] }
    obtain ⟨h, hhleg, hhuniq⟩ := hcolT (S.G Z) dZ
    refine ⟨h, ?_, ?_⟩
    · let dL : SeqCocone D (S.G Z) :=
        { leg := fun n => C.comp f (c.leg n)
          comm := fun n => by rw [C.comp_assoc, c.comm n] }
      obtain ⟨u, _, hu⟩ := hcol (S.G Z) dL
      have h1 : C.comp h pL = u := hu (C.comp h pL) (fun n => by
        rw [C.comp_assoc, hpL n, ← C.comp_assoc, hhleg n]; exact hleg_eq n)
      have h2 : f = u := hu f (fun _ => rfl)
      exact h1.trans h2.symm
    · intro h' hh'
      apply hhuniq h'
      intro n
      apply hleg_uniq n
      rw [C.comp_assoc, ← hpL n, ← C.comp_assoc, hh']

-- ============================================================================
-- Section 3: Concrete Nontrivial Grothendieck Prestable Witness (ℤ-Graded Pointed Sets)
-- ============================================================================

private structure PtdSet where
  Carrier : Type 0
  pt : Carrier

private structure PtdHom (A B : PtdSet) where
  toFun : A.Carrier → B.Carrier
  map_pt : toFun A.pt = B.pt

private lemma ptdHom_ext {A B : PtdSet} {f g : PtdHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with | mk f1 hf1 =>
  cases g with | mk f2 hf2 =>
  have heq : f1 = f2 := funext h
  subst heq; rfl

private def ZPtdCat : PointedCat where
  Obj := Int → PtdSet
  Hom := fun X Y => ∀ k : Int, PtdHom (X k) (Y k)
  id := fun _ _ => ⟨fun x => x, rfl⟩
  comp := fun g f k => ⟨fun x => (g k).toFun ((f k).toFun x), by rw [(f k).map_pt, (g k).map_pt]⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  zero := fun _ => ⟨PUnit, PUnit.unit⟩
  toZero := fun _ _ => ⟨fun _ => PUnit.unit, rfl⟩
  fromZero := fun X k => ⟨fun _ => (X k).pt, rfl⟩
  toZero_uniq := fun f => funext fun k => ptdHom_ext fun _ => rfl
  fromZero_uniq := fun f => funext fun k => ptdHom_ext fun x => by
    cases x; exact (f k).map_pt

private def ptdCast {P Q : PtdSet} (h : P = Q) : PtdHom P Q where
  toFun := fun x => cast (congrArg PtdSet.Carrier h) x
  map_pt := by cases h; rfl

private lemma ptdCast_comp {P Q R : PtdSet} (h1 : P = Q) (h2 : Q = R) (x : P.Carrier) :
    (ptdCast h2).toFun ((ptdCast h1).toFun x) = (ptdCast (h1.trans h2)).toFun x := by
  cases h1; cases h2; rfl

private lemma ptdCast_cancel {P Q : PtdSet} (h1 : P = Q) (h2 : Q = P) (x : P.Carrier) :
    (ptdCast h2).toFun ((ptdCast h1).toFun x) = x := by
  cases h1; rfl

private lemma ptdCast_rfl {P : PtdSet} (x : P.Carrier) : (ptdCast (rfl : P = P)).toFun x = x := rfl

private lemma ptdCast_nat {P P' Q Q' : PtdSet} (hP : P = P') (hQ : Q = Q') (f : PtdHom P Q) (x : P.Carrier) :
    (ptdCast hQ).toFun (f.toFun x) = (cast (by rw [hP, hQ]) f : PtdHom P' Q').toFun ((ptdCast hP).toFun x) := by
  cases hP; cases hQ; rfl

private def ZPtdShift : AutoEquiv ZPtdCat.toCat where
  F := fun X k => X (k - 1)
  mapF := fun f k => f (k - 1)
  mapF_id := fun _ => rfl
  mapF_comp := fun _ _ => rfl
  G := fun X k => X (k + 1)
  mapG := fun f k => f (k + 1)
  mapG_id := fun _ => rfl
  mapG_comp := fun _ _ => rfl
  unit := fun X =>
    { hom := fun k => ptdCast (congrArg X (by omega : k = k + 1 - 1))
      inv := fun k => ptdCast (congrArg X (by omega : k + 1 - 1 = k))
      inv_hom := funext fun k => ptdHom_ext fun x =>
        ptdCast_cancel (congrArg X (by omega : k = k + 1 - 1)) (congrArg X (by omega : k + 1 - 1 = k)) x
      hom_inv := funext fun k => ptdHom_ext fun x =>
        ptdCast_cancel (congrArg X (by omega : k + 1 - 1 = k)) (congrArg X (by omega : k = k + 1 - 1)) x }
  unit_nat := fun {X Y} f => funext fun k => ptdHom_ext fun x => by
    dsimp [ZPtdCat]
    have hnat : ∀ (a b : Int) (h : a = b) (u : (X a).Carrier),
        (ptdCast (congrArg Y h)).toFun ((f a).toFun u) = (f b).toFun ((ptdCast (congrArg X h)).toFun u) := by
      intro a b h u; cases h; rfl
    exact hnat k (k + 1 - 1) (by omega) x
  counit := fun X =>
    { hom := fun k => ptdCast (congrArg X (by omega : k - 1 + 1 = k))
      inv := fun k => ptdCast (congrArg X (by omega : k = k - 1 + 1))
      inv_hom := funext fun k => ptdHom_ext fun x =>
        ptdCast_cancel (congrArg X (by omega : k - 1 + 1 = k)) (congrArg X (by omega : k = k - 1 + 1)) x
      hom_inv := funext fun k => ptdHom_ext fun x =>
        ptdCast_cancel (congrArg X (by omega : k = k - 1 + 1)) (congrArg X (by omega : k - 1 + 1 = k)) x }
  counit_nat := fun {X Y} f => funext fun k => ptdHom_ext fun x => by
    dsimp [ZPtdCat]
    have hnat : ∀ (a b : Int) (h : a = b) (u : (X a).Carrier),
        (f b).toFun ((ptdCast (congrArg X h)).toFun u) = (ptdCast (congrArg Y h)).toFun ((f a).toFun u) := by
      intro a b h u; cases h; rfl
    exact hnat (k - 1 + 1) k (by omega) x

private def ZPtdTStruct : TStructure ZPtdCat ZPtdShift where
  isConn := fun X => ∀ k : Int, k < 0 → ∀ x : (X k).Carrier, x = (X k).pt
  isTrunc := fun X => ∀ k : Int, 0 < k → ∀ x : (X k).Carrier, x = (X k).pt
  zero_conn := fun _ _ _ => rfl
  zero_trunc := fun _ _ _ => rfl
  conn_iso := fun {X Y} iso hX k hk y => by
    have hx := hX k hk ((iso.inv k).toFun y)
    have h1 := congrArg (iso.hom k).toFun hx
    have h2 : (iso.hom k).toFun ((iso.inv k).toFun y) = y :=
      congrArg (fun f => (f k).toFun y) iso.hom_inv
    rw [h2, (iso.hom k).map_pt] at h1
    exact h1
  trunc_iso := fun {X Y} iso hX k hk y => by
    have hx := hX k hk ((iso.inv k).toFun y)
    have h1 := congrArg (iso.hom k).toFun hx
    have h2 : (iso.hom k).toFun ((iso.inv k).toFun y) = y :=
      congrArg (fun f => (f k).toFun y) iso.hom_inv
    rw [h2, (iso.hom k).map_pt] at h1
    exact h1
  susp_conn := fun X hX k hk x => hX (k - 1) (by omega) x
  loop_trunc := fun Y hY k hk y => hY (k + 1) (by omega) y
  orthog := fun X Y hX hY f => funext fun k => ptdHom_ext fun x => by
    dsimp [ZPtdCat, PointedCat.zeroMor, ZPtdShift]
    by_cases hk : k < 0
    · rw [hX k hk x, (f k).map_pt]; rfl
    · exact hY (k + 1) (by omega) ((f k).toFun x)
  trunc_decomp := fun X => by
    let A : ZPtdCat.Obj := fun k => if 0 ≤ k then X k else ⟨PUnit, PUnit.unit⟩
    let B : ZPtdCat.Obj := fun k => if k ≤ 0 then X (k - 1) else ⟨PUnit, PUnit.unit⟩
    let i : ZPtdCat.Hom A X := fun k =>
      if hk : 0 ≤ k then
        ptdCast (by dsimp [A]; rw [if_pos hk])
      else
        ⟨fun _ => (X k).pt, rfl⟩
    let p : ZPtdCat.Hom X (ZPtdShift.G B) := fun k =>
      if hk : k < 0 then
        ptdCast (by dsimp [ZPtdShift, B]; rw [if_pos (by omega)]; congr 1; omega)
      else
        ⟨fun _ => (ZPtdShift.G B k).pt, rfl⟩
    have hsub : ∀ (P : PtdSet), P = ⟨PUnit, PUnit.unit⟩ → ∀ u v : P.Carrier, u = v := by
      intro P hP u v; cases hP; cases u; cases v; rfl
    refine ⟨A, B, i, p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk x
      exact hsub (A k) (by dsimp [A]; rw [if_neg (by omega)]) x (A k).pt
    · intro k hk x
      exact hsub (B k) (by dsimp [B]; rw [if_neg (by omega)]) x (B k).pt
    · funext k; apply ptdHom_ext; intro x
      dsimp [ZPtdCat, PointedCat.zeroMor, i, p]
      by_cases hk : k < 0
      · rw [dif_pos hk, dif_neg (by omega)]
        exact (ptdCast _).map_pt
      · rw [dif_neg hk]
    · intro W hW f
      let g : ZPtdCat.Hom W A := fun k =>
        if hk : 0 ≤ k then
          ⟨fun w => (ptdCast (by dsimp [A]; rw [if_pos hk] : X k = A k)).toFun ((f k).toFun w), by
            rw [(f k).map_pt]; exact (ptdCast _).map_pt⟩
        else
          ⟨fun _ => (A k).pt, rfl⟩
      refine ⟨g, ?_, ?_⟩
      · funext k; apply ptdHom_ext; intro w
        dsimp [ZPtdCat, i, g]
        by_cases hk : 0 ≤ k
        · rw [dif_pos hk, dif_pos hk]
          exact ptdCast_cancel (by dsimp [A]; rw [if_pos hk] : X k = A k) (by dsimp [A]; rw [if_pos hk] : A k = X k) _
        · rw [dif_neg hk, dif_neg hk, hW k (by omega) w]; exact (f k).map_pt.symm
      · intro g' hg'
        funext k; apply ptdHom_ext; intro w
        by_cases hk : 0 ≤ k
        · have h1 := congrArg (fun m => (m k).toFun w) hg'
          dsimp only [ZPtdCat, i, g] at h1 ⊢
          rw [dif_pos hk] at h1 ⊢
          dsimp only at h1 ⊢
          rw [← h1]; exact (ptdCast_cancel _ _ _).symm
        · exact hsub (A k) (by dsimp [A]; rw [if_neg hk]) _ _
    · intro Z hZ f
      let h : ZPtdCat.Hom (ZPtdShift.G B) (ZPtdShift.G Z) := fun k =>
        if hk : k < 0 then
          ⟨fun b => (f k).toFun ((ptdCast (by dsimp [ZPtdShift, B]; rw [if_pos (by omega)]; congr 1; omega : ZPtdShift.G B k = X k)).toFun b), by
            rw [(ptdCast _).map_pt, (f k).map_pt]⟩
        else
          ⟨fun _ => (ZPtdShift.G Z k).pt, rfl⟩
      refine ⟨h, ?_, ?_⟩
      · funext k; apply ptdHom_ext; intro x
        dsimp [ZPtdCat, h, p]
        by_cases hk : k < 0
        · rw [dif_pos hk, dif_pos hk]; dsimp only
          exact congrArg (f k).toFun (ptdCast_cancel (by dsimp [ZPtdShift, B]; rw [if_pos (by omega)]; congr 1; omega : X k = ZPtdShift.G B k) (by dsimp [ZPtdShift, B]; rw [if_pos (by omega)]; congr 1; omega : ZPtdShift.G B k = X k) x)
        · rw [dif_neg hk]
          exact (hZ (k + 1) (by omega) ((f k).toFun x)).symm
      · intro h' hh'
        funext k; apply ptdHom_ext; intro b
        by_cases hk : k < 0
        · have h1 := congrArg (fun m => (m k).toFun
              ((ptdCast (by dsimp [ZPtdShift, B]; rw [if_pos (by omega)]; congr 1; omega : ZPtdShift.G B k = X k)).toFun b)) hh'
          dsimp [ZPtdCat, h, p] at h1 ⊢
          rw [dif_pos hk] at h1 ⊢
          rw [ptdCast_comp] at h1
          exact h1
        · dsimp [h]
          rw [dif_neg hk]
          exact hZ (k + 1) (by omega) ((h' k).toFun b)
    · intro hBzero
      have hXneg : ∀ k : Int, k < 0 → ∀ x : (X k).Carrier, x = (X k).pt := by
        intro k hk x
        have hp_uniq : p = ZPtdCat.zeroMor X (ZPtdShift.G B) := by
          obtain ⟨u, hu⟩ := hBzero.2 X
          exact (hu p).trans (hu _).symm
        have h1 := congrArg (fun m => (m k).toFun x) hp_uniq
        dsimp [p, ZPtdCat, PointedCat.zeroMor] at h1
        rw [dif_pos hk] at h1
        have h2 := congrArg (ptdCast (by dsimp [ZPtdShift, B]; rw [if_pos (by omega)]; congr 1; omega :
          ZPtdShift.G B k = X k)).toFun h1
        rw [ptdCast_comp, ptdCast_rfl, (ptdCast _).map_pt] at h2
        exact h2
      let iInv : ZPtdCat.Hom X A := fun k =>
        if hk : 0 ≤ k then
          ptdCast (by dsimp [A]; rw [if_pos hk] : X k = A k)
        else
          ⟨fun _ => (A k).pt, rfl⟩
      refine ⟨iInv, ?_, ?_⟩
      · funext k; apply ptdHom_ext; intro a
        dsimp [ZPtdCat, i, iInv]
        by_cases hk : 0 ≤ k
        · rw [dif_pos hk, dif_pos hk]
          exact ptdCast_cancel (by dsimp [A]; rw [if_pos hk] : A k = X k) (by dsimp [A]; rw [if_pos hk] : X k = A k) a
        · exact hsub (A k) (by dsimp [A]; rw [if_neg hk]) _ _
      · funext k; apply ptdHom_ext; intro x
        dsimp [ZPtdCat, i, iInv]
        by_cases hk : 0 ≤ k
        · rw [dif_pos hk, dif_pos hk]
          exact ptdCast_cancel (by dsimp [A]; rw [if_pos hk] : X k = A k) (by dsimp [A]; rw [if_pos hk] : A k = X k) _
        · rw [dif_neg hk]
          exact (hXneg k (by omega) x).symm

-- Sequential colimits in `ZPtdCat`
private def iterStep (D : SeqDiag ZPtdCat.toCat) (k : Int) :
    ∀ (n d : Nat), (D.obj n k).Carrier → (D.obj (n + d) k).Carrier
  | _, 0, x => x
  | n, d + 1, x => (D.step (n + d) k).toFun (iterStep D k n d x)

private lemma iterStep_pt (D : SeqDiag ZPtdCat.toCat) (k : Int) (n d : Nat) :
    iterStep D k n d (D.obj n k).pt = (D.obj (n + d) k).pt := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [iterStep]
    rw [ih, (D.step (n + d) k).map_pt]; rfl

private lemma iterStep_add (D : SeqDiag ZPtdCat.toCat) (k : Int) (n d1 d2 : Nat)
    (x : (D.obj n k).Carrier) :
    iterStep D k (n + d1) d2 (iterStep D k n d1 x) =
      cast (by rw [Nat.add_assoc]) (iterStep D k n (d1 + d2) x) := by
  induction d2 with
  | zero => rfl
  | succ d2 ih =>
    dsimp only [iterStep]
    rw [ih]
    have hstep : ∀ (m1 m2 : Nat) (h : m1 = m2) (u : (D.obj m1 k).Carrier),
        (D.step m2 k).toFun (cast (by rw [h]) u) = cast (by rw [h]) ((D.step m1 k).toFun u) := by
      intro m1 m2 h u; cases h; rfl
    exact hstep (n + (d1 + d2)) (n + d1 + d2) (Nat.add_assoc n d1 d2).symm _

private lemma iterStep_leg {D : SeqDiag ZPtdCat.toCat} {M : ZPtdCat.Obj}
    (c : SeqCocone D M) (k : Int) (n d : Nat) (x : (D.obj n k).Carrier) :
    (c.leg (n + d) k).toFun (iterStep D k n d x) = (c.leg n k).toFun x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only [iterStep]
    have hc := congrArg (fun f => (f k).toFun (iterStep D k n d x)) (c.comm (n + d))
    exact hc.trans ih

private lemma iterStep_cast (D : SeqDiag ZPtdCat.toCat) (k : Int) {m1 m2 : Nat} (hm : m1 = m2)
    (d : Nat) (x : (D.obj m1 k).Carrier) :
    iterStep D k m2 d (cast (by rw [hm]) x) = cast (by rw [hm]) (iterStep D k m1 d x) := by
  cases hm; rfl

private lemma iterStep_eq_d (D : SeqDiag ZPtdCat.toCat) (k : Int) (n : Nat) {d1 d2 : Nat} (hd : d1 = d2)
    (x : (D.obj n k).Carrier) :
    iterStep D k n d1 x = cast (by rw [hd]) (iterStep D k n d2 x) := by
  cases hd; rfl

private lemma cast_trans_eq {α β γ : Type} (h1 : α = β) (h2 : β = γ) (x : α) :
    cast h2 (cast h1 x) = cast (h1.trans h2) x := by
  cases h1; cases h2; rfl

private lemma cast_inj_eq {α β : Type} (h : α = β) {x y : α} (hxy : cast h x = cast h y) : x = y := by
  cases h; exact hxy

private def SeqRel (D : SeqDiag ZPtdCat.toCat) (k : Int)
    (a b : Σ n : Nat, (D.obj n k).Carrier) : Prop :=
  ∃ d1 d2 : Nat, ∃ h : a.1 + d1 = b.1 + d2,
    cast (by rw [h]) (iterStep D k a.1 d1 a.2) = iterStep D k b.1 d2 b.2

private lemma seqRel_refl (D : SeqDiag ZPtdCat.toCat) (k : Int) (a : Σ n : Nat, (D.obj n k).Carrier) :
    SeqRel D k a a :=
  ⟨0, 0, rfl, rfl⟩

private lemma seqRel_symm (D : SeqDiag ZPtdCat.toCat) (k : Int)
    {a b : Σ n : Nat, (D.obj n k).Carrier} (h : SeqRel D k a b) : SeqRel D k b a := by
  obtain ⟨d1, d2, heq, hval⟩ := h
  refine ⟨d2, d1, heq.symm, ?_⟩
  apply cast_inj_eq (by rw [heq] : (D.obj (a.1 + d1) k).Carrier = (D.obj (b.1 + d2) k).Carrier)
  rw [cast_trans_eq]
  exact hval.symm

private lemma seqRel_trans (D : SeqDiag ZPtdCat.toCat) (k : Int)
    {a b c : Σ n : Nat, (D.obj n k).Carrier}
    (h1 : SeqRel D k a b) (h2 : SeqRel D k b c) : SeqRel D k a c := by
  obtain ⟨d1, d2, heq1, hval1⟩ := h1
  obtain ⟨e1, e2, heq2, hval2⟩ := h2
  refine ⟨d1 + e1, e2 + d2, by omega, ?_⟩
  apply cast_inj_eq (by rw [Nat.add_assoc] : (D.obj (c.1 + (e2 + d2)) k).Carrier = (D.obj (c.1 + e2 + d2) k).Carrier)
  rw [cast_trans_eq, ← iterStep_add D k c.1 e2 d2 c.2, ← hval2, iterStep_cast D k heq2,
    iterStep_add D k b.1 e1 d2 b.2, cast_trans_eq]
  have hcomm : e1 + d2 = d2 + e1 := Nat.add_comm e1 d2
  rw [iterStep_eq_d D k b.1 hcomm, cast_trans_eq]
  have hstep : cast (by rw [Nat.add_assoc] : (D.obj (b.1 + (d2 + e1)) k).Carrier = (D.obj (b.1 + d2 + e1) k).Carrier)
      (iterStep D k b.1 (d2 + e1) b.2) =
      iterStep D k (b.1 + d2) e1 (iterStep D k b.1 d2 b.2) :=
    (iterStep_add D k b.1 d2 e1 b.2).symm
  apply cast_inj_eq (congrArg (fun m => (D.obj m k).Carrier) (by rw [← heq2]; omega : c.1 + e2 + d2 = b.1 + d2 + e1))
  rw [cast_trans_eq, cast_trans_eq]
  have hL : cast (congrArg (fun m => (D.obj m k).Carrier) (by rw [← heq1]; omega : a.1 + (d1 + e1) = b.1 + d2 + e1))
      (iterStep D k a.1 (d1 + e1) a.2) =
      iterStep D k (b.1 + d2) e1 (iterStep D k b.1 d2 b.2) := by
    rw [← hval1, iterStep_cast D k heq1, iterStep_add D k a.1 d1 e1 a.2, cast_trans_eq]
  exact hL.trans hstep.symm

private def zPtdColimObj (D : SeqDiag ZPtdCat.toCat) : ZPtdCat.Obj := fun k =>
  { Carrier := Quotient ⟨SeqRel D k, seqRel_refl D k, seqRel_symm D k, seqRel_trans D k⟩
    pt := Quotient.mk _ ⟨0, (D.obj 0 k).pt⟩ }

private def zPtdColimCocone (D : SeqDiag ZPtdCat.toCat) : SeqCocone D (zPtdColimObj D) where
  leg := fun n k =>
    { toFun := fun x => Quotient.mk _ ⟨n, x⟩
      map_pt := Quotient.sound ⟨0, n, (Nat.zero_add n).symm, by
        dsimp only [iterStep]
        rw [iterStep_pt D k 0 n]
        have hpt : ∀ (m1 m2 : Nat) (h : m1 = m2), cast (by rw [h] : (D.obj m1 k).Carrier = (D.obj m2 k).Carrier) (D.obj m1 k).pt = (D.obj m2 k).pt := by
          intro m1 m2 h; cases h; rfl
        exact hpt n (0 + n) (Nat.zero_add n).symm⟩ }
  comm := fun n => funext fun k => ptdHom_ext fun x =>
    Quotient.sound ⟨0, 1, rfl, rfl⟩

private lemma zPtdColim_isColimit (D : SeqDiag ZPtdCat.toCat) :
    IsSeqColimit (zPtdColimCocone D) := by
  intro M d
  let u : ZPtdCat.Hom (zPtdColimObj D) M := fun k =>
    { toFun := Quotient.lift (fun a => (d.leg a.1 k).toFun a.2) (fun a b hab => by
        obtain ⟨d1, d2, heq, hval⟩ := hab
        have h1 := iterStep_leg d k a.1 d1 a.2
        have h2 := iterStep_leg d k b.1 d2 b.2
        have hleg : ∀ (m1 m2 : Nat) (h : m1 = m2) (x : (D.obj m1 k).Carrier),
            (d.leg m2 k).toFun (cast (by rw [h]) x) = (d.leg m1 k).toFun x := by
          intro m1 m2 h x; cases h; rfl
        rw [← h1, ← h2, ← hval, hleg _ _ heq])
      map_pt := (d.leg 0 k).map_pt }
  refine ⟨u, ?_, ?_⟩
  · intro n
    funext k; apply ptdHom_ext; intro x; rfl
  · intro u' hu'
    funext k; apply ptdHom_ext; intro q
    refine Quotient.inductionOn q fun a => ?_
    exact congrArg (fun f => (f k).toFun a.2) (hu' a.1)

private lemma zPtd_hasSeqColimits : HasSeqColimits ZPtdCat.toCat :=
  fun D => ⟨zPtdColimObj D, zPtdColimCocone D, zPtdColim_isColimit D⟩

private lemma zPtd_seqColimitCompatible : SeqColimitCompatible ZPtdTStruct := by
  intro D L c htrunc hcol
  -- `L` is isomorphic to `zPtdColimObj D`
  obtain ⟨u, _, _⟩ := hcol (zPtdColimObj D) (zPtdColimCocone D)
  obtain ⟨v, hvleg, _⟩ := zPtdColim_isColimit D L c
  have huv : ZPtdCat.comp v u = ZPtdCat.id L := by
    obtain ⟨w, _, hw⟩ := hcol L c
    have h1 : ZPtdCat.comp v u = w := hw _ (fun n => by
      rw [ZPtdCat.comp_assoc, ‹∀ n, ZPtdCat.comp u (c.leg n) = (zPtdColimCocone D).leg n› n, hvleg n])
    have h2 : ZPtdCat.id L = w := hw (ZPtdCat.id L) (fun n => ZPtdCat.id_comp _)
    exact h1.trans h2.symm
  have hvu : ZPtdCat.comp u v = ZPtdCat.id (zPtdColimObj D) := by
    obtain ⟨w, _, hw⟩ := zPtdColim_isColimit D (zPtdColimObj D) (zPtdColimCocone D)
    have h1 : ZPtdCat.comp u v = w := hw _ (fun n => by
      rw [ZPtdCat.comp_assoc, hvleg n, ‹∀ n, ZPtdCat.comp u (c.leg n) = (zPtdColimCocone D).leg n› n])
    have h2 : ZPtdCat.id (zPtdColimObj D) = w := hw (ZPtdCat.id _) (fun n => ZPtdCat.id_comp _)
    exact h1.trans h2.symm
  apply ZPtdTStruct.trunc_iso ⟨v, u, hvu, huv⟩
  intro k hk q
  refine Quotient.inductionOn q fun a => ?_
  have ha : a = ⟨a.1, (D.obj a.1 k).pt⟩ := by
    cases a with | mk n x =>
    congr 1
    exact htrunc n k hk x
  rw [ha]
  exact ((zPtdColimCocone D).leg a.1 k).map_pt

private lemma zPtd_conn_nontrivial : ¬ IsTrivialCat (ConnectiveCat ZPtdTStruct) := by
  intro htriv
  let B0 : ZPtdCat.Obj := fun k => if k = 0 then ⟨Bool, false⟩ else ⟨PUnit, PUnit.unit⟩
  have hB0 : ZPtdTStruct.isConn B0 := by
    intro k hk x
    have hunit : B0 k = ⟨PUnit, PUnit.unit⟩ := by dsimp [B0]; rw [if_neg (by omega)]
    have hsub : ∀ (P : PtdSet), P = ⟨PUnit, PUnit.unit⟩ → ∀ u : P.Carrier, u = P.pt := by
      intro P hP u; cases hP; cases u; rfl
    exact hsub (B0 k) hunit x
  let obj : (ConnectiveCat ZPtdTStruct).Obj := ⟨B0, hB0⟩
  obtain ⟨_, _, huniq⟩ := htriv.2 obj obj
  have h1 : ZPtdCat.id B0 = ZPtdCat.zeroMor B0 B0 :=
    (huniq (ZPtdCat.id B0)).trans (huniq (ZPtdCat.zeroMor B0 B0)).symm
  have h2 := congrArg (fun f => (f 0).toFun (cast (by dsimp [B0]) true)) h1
  dsimp [ZPtdCat, PointedCat.zeroMor, B0] at h2
  exact Bool.noConfusion h2

-- Sequential colimits in `ConnectiveCat ZPtdTStruct` preserve pullbacks
private lemma zPtd_seqColimitsPreservePullbacks :
    SeqColimitsPreservePullbacks (ConnectiveCat ZPtdTStruct) := by
  intro DP DX DY DZ p₁ p₂ f g hpb LP LX LY LZ cP cX cY cZ hcP hcX hcY hcZ p₁L p₂L fL gL
    hp₁L hp₂L hfL hgL
  -- Helper: forget connective subtype to `ZPtdCat`
  let fDiag : SeqDiag (ConnectiveCat ZPtdTStruct) → SeqDiag ZPtdCat.toCat := fun D =>
    { obj := fun n => (D.obj n).1, step := D.step }
  let fCoc : ∀ {D : SeqDiag (ConnectiveCat ZPtdTStruct)} {L : (ConnectiveCat ZPtdTStruct).Obj},
      SeqCocone D L → SeqCocone (fDiag D) L.1 := fun c =>
    { leg := c.leg, comm := c.comm }
  -- Any colimit in `ConnectiveCat ZPtdTStruct` is isomorphic to `zPtdColimObj (fDiag D)`
  have hColIso : ∀ {D : SeqDiag (ConnectiveCat ZPtdTStruct)} {L : (ConnectiveCat ZPtdTStruct).Obj}
      (c : SeqCocone D L), IsSeqColimit c →
      ∃ (e : Iso ZPtdCat.toCat L.1 (zPtdColimObj (fDiag D))),
        (∀ n, ZPtdCat.comp e.hom (c.leg n) = (zPtdColimCocone (fDiag D)).leg n) ∧
        (∀ n, ZPtdCat.comp e.inv ((zPtdColimCocone (fDiag D)).leg n) = c.leg n) := by
    intro D L c hc
    have hQconn : ZPtdTStruct.isConn (zPtdColimObj (fDiag D)) :=
      conn_closed_seqColimit ZPtdTStruct (fDiag D) (zPtdColimObj (fDiag D))
        (zPtdColimCocone (fDiag D)) (fun n => (D.obj n).2) (zPtdColim_isColimit (fDiag D))
    let QL : (ConnectiveCat ZPtdTStruct).Obj := ⟨zPtdColimObj (fDiag D), hQconn⟩
    let Qc : SeqCocone D QL := { leg := (zPtdColimCocone (fDiag D)).leg, comm := (zPtdColimCocone (fDiag D)).comm }
    obtain ⟨u, huleg, _⟩ := hc QL Qc
    obtain ⟨v, hvleg, _⟩ := zPtdColim_isColimit (fDiag D) L.1 (fCoc c)
    have hvu : ZPtdCat.comp v u = ZPtdCat.id L.1 := by
      obtain ⟨w, _, hw⟩ := hc L c
      exact (hw _ (fun n => (ZPtdCat.comp_assoc v u (c.leg n)).trans ((congrArg (ZPtdCat.comp v) (huleg n)).trans (hvleg n)))).trans
        (hw (ZPtdCat.id L.1) (fun _ => ZPtdCat.id_comp _)).symm
    have huv : ZPtdCat.comp u v = ZPtdCat.id (zPtdColimObj (fDiag D)) := by
      obtain ⟨w, _, hw⟩ := zPtdColim_isColimit (fDiag D) (zPtdColimObj (fDiag D)) (zPtdColimCocone (fDiag D))
      exact (hw _ (fun n => (ZPtdCat.comp_assoc u v ((zPtdColimCocone (fDiag D)).leg n)).trans ((congrArg (ZPtdCat.comp u) (hvleg n)).trans (huleg n)))).trans
        (hw (ZPtdCat.id _) (fun _ => ZPtdCat.id_comp _)).symm
    exact ⟨⟨u, v, hvu, huv⟩, huleg, hvleg⟩
  obtain ⟨eP, hePh, hePi⟩ := hColIso cP hcP
  obtain ⟨eX, heXh, heXi⟩ := hColIso cX hcX
  obtain ⟨eY, heYh, heYi⟩ := hColIso cY hcY
  obtain ⟨eZ, heZh, heZi⟩ := hColIso cZ hcZ
  -- First, commutativity of the colimit square: `fL ∘ p₁L = gL ∘ p₂L`
  have hsq : ZPtdCat.comp fL p₁L = ZPtdCat.comp gL p₂L := by
    let dZ : SeqCocone DP LZ :=
      { leg := fun n => ZPtdCat.comp (cZ.leg n) (ZPtdCat.comp (f.comp n) (p₁.comp n))
        comm := fun n =>
          (ZPtdCat.comp_assoc (cZ.leg (n + 1)) (ZPtdCat.comp (f.comp (n + 1)) (p₁.comp (n + 1))) (DP.step n)).trans
            ((congrArg (ZPtdCat.comp (cZ.leg (n + 1)))
              ((ZPtdCat.comp_assoc (f.comp (n + 1)) (p₁.comp (n + 1)) (DP.step n)).trans
                ((congrArg (ZPtdCat.comp (f.comp (n + 1))) (p₁.nat n).symm).trans
                  ((ZPtdCat.comp_assoc (f.comp (n + 1)) (DX.step n) (p₁.comp n)).symm.trans
                    (congrArg (fun m => ZPtdCat.comp m (p₁.comp n)) (f.nat n).symm))))).trans
              ((ZPtdCat.comp_assoc (cZ.leg (n + 1)) (ZPtdCat.comp (DZ.step n) (f.comp n)) (p₁.comp n)).symm.trans
                ((congrArg (fun m => ZPtdCat.comp m (p₁.comp n))
                  ((ZPtdCat.comp_assoc (cZ.leg (n + 1)) (DZ.step n) (f.comp n)).symm.trans
                    (congrArg (fun m => ZPtdCat.comp m (f.comp n)) (cZ.comm n)))).trans
                  (ZPtdCat.comp_assoc (cZ.leg n) (f.comp n) (p₁.comp n))))) }
    obtain ⟨w, _, hw⟩ := hcP LZ dZ
    have h1 : ZPtdCat.comp fL p₁L = w := hw _ (fun n =>
      (ZPtdCat.comp_assoc fL p₁L (cP.leg n)).trans
        ((congrArg (ZPtdCat.comp fL) (hp₁L n)).trans
          ((ZPtdCat.comp_assoc fL (cX.leg n) (p₁.comp n)).symm.trans
            ((congrArg (fun m => ZPtdCat.comp m (p₁.comp n)) (hfL n)).trans
              (ZPtdCat.comp_assoc (cZ.leg n) (f.comp n) (p₁.comp n))))))
    have h2 : ZPtdCat.comp gL p₂L = w := hw _ (fun n =>
      (ZPtdCat.comp_assoc gL p₂L (cP.leg n)).trans
        ((congrArg (ZPtdCat.comp gL) (hp₂L n)).trans
          ((ZPtdCat.comp_assoc gL (cY.leg n) (p₂.comp n)).symm.trans
            ((congrArg (fun m => ZPtdCat.comp m (p₂.comp n)) (hgL n)).trans
              ((ZPtdCat.comp_assoc (cZ.leg n) (g.comp n) (p₂.comp n)).trans
                (congrArg (ZPtdCat.comp (cZ.leg n)) (hpb n).1.symm))))))
    exact h1.trans h2.symm
  -- Helper: naturality of `iterStep` under a `SeqNat`
  have hIterNat : ∀ {D₁ D₂ : SeqDiag (ConnectiveCat ZPtdTStruct)} (α : SeqNat D₁ D₂)
      (k : Int) (n d : Nat) (x : ((D₁.obj n).1 k).Carrier),
      (α.comp (n + d) k).toFun (iterStep (fDiag D₁) k n d x) =
        iterStep (fDiag D₂) k n d ((α.comp n k).toFun x) := by
    intro D₁ D₂ α k n d x
    induction d with
    | zero => rfl
    | succ d ih =>
      dsimp only [iterStep, fDiag]
      have hnat := congrArg (fun m => (m k).toFun (iterStep (fDiag D₁) k n d x)) (α.nat (n + d))
      exact hnat.symm.trans (congrArg (D₂.step (n + d) k).toFun ih)
  -- Helper: pointwise pullback property at stage `n` and degree `k`
  have hPbPt : ∀ (n : Nat) (k : Int) (x : ((DX.obj n).1 k).Carrier) (y : ((DY.obj n).1 k).Carrier),
      (f.comp n k).toFun x = (g.comp n k).toFun y →
      ∃ z : ((DP.obj n).1 k).Carrier,
        (p₁.comp n k).toFun z = x ∧ (p₂.comp n k).toFun z = y ∧
        ∀ z' : ((DP.obj n).1 k).Carrier,
          (p₁.comp n k).toFun z' = x → (p₂.comp n k).toFun z' = y → z' = z := by
    intro n k x y hxy
    -- Test with the 2-element pointed set `Bool` at degree `k` (and `PUnit` elsewhere)
    -- Wait: if `k < 0`, all connective objects are trivial (`x = pt`, `y = pt`, `z = pt`)!
    by_cases hk : k < 0
    · refine ⟨((DP.obj n).1 k).pt, ?_, ?_, fun z' _ _ => (DP.obj n).2 k hk z'⟩
      · rw [(p₁.comp n k).map_pt]; exact ((DX.obj n).2 k hk x).symm
      · rw [(p₂.comp n k).map_pt]; exact ((DY.obj n).2 k hk y).symm
    · let W : ZPtdCat.Obj := fun j => if j = k then ⟨Bool, false⟩ else ⟨PUnit, PUnit.unit⟩
      have hW : ZPtdTStruct.isConn W := fun j hj w => by
        have hWunit : W j = ⟨PUnit, PUnit.unit⟩ := by dsimp [W]; rw [if_neg (by omega)]
        have hsub : ∀ (P : PtdSet), P = ⟨PUnit, PUnit.unit⟩ → ∀ u : P.Carrier, u = P.pt := by
          intro P hP u; cases hP; cases u; rfl
        exact hsub (W j) hWunit w
      have hWpt : ∀ (P : PtdSet) (h : P = ⟨Bool, false⟩),
          (cast (congrArg PtdSet.Carrier h) P.pt : Bool) = false := by
        intro P h; cases h; rfl
      let uW : ZPtdCat.Hom W (DX.obj n).1 := fun j =>
        if hjk : j = k then
          ⟨fun b => if (cast (by dsimp [W]; rw [if_pos hjk]) b : Bool) then cast (by rw [hjk]) x else ((DX.obj n).1 j).pt, by
            have hpt : (cast (by dsimp [W]; rw [if_pos hjk]) (W j).pt : Bool) = false :=
              hWpt (W j) (by dsimp [W]; rw [if_pos hjk])
            rw [hpt]; rfl⟩
        else ⟨fun _ => ((DX.obj n).1 j).pt, rfl⟩
      let vW : ZPtdCat.Hom W (DY.obj n).1 := fun j =>
        if hjk : j = k then
          ⟨fun b => if (cast (by dsimp [W]; rw [if_pos hjk]) b : Bool) then cast (by rw [hjk]) y else ((DY.obj n).1 j).pt, by
            have hpt : (cast (by dsimp [W]; rw [if_pos hjk]) (W j).pt : Bool) = false :=
              hWpt (W j) (by dsimp [W]; rw [if_pos hjk])
            rw [hpt]; rfl⟩
        else ⟨fun _ => ((DY.obj n).1 j).pt, rfl⟩
      have huvW : ZPtdCat.comp (f.comp n) uW = ZPtdCat.comp (g.comp n) vW := by
        funext j; apply ptdHom_ext; intro b
        dsimp only [ZPtdCat, uW, vW]
        by_cases hjk : j = k
        · rw [dif_pos hjk, dif_pos hjk]
          subst hjk; dsimp only
          cases (cast (by dsimp [W]; rw [if_pos rfl]) b : Bool)
          · exact ((f.comp n j).map_pt).trans ((g.comp n j).map_pt).symm
          · exact hxy
        · rw [dif_neg hjk, dif_neg hjk]; dsimp only
          exact ((f.comp n j).map_pt).trans ((g.comp n j).map_pt).symm
      obtain ⟨hW', hh1, hh2, hhuniq⟩ := (hpb n).2 ⟨W, hW⟩ uW vW huvW
      let bt : (W k).Carrier := cast (by dsimp [W]; rw [if_pos rfl]) true
      have hbt : (cast (by dsimp [W]; rw [if_pos rfl]) bt : Bool) = true := by
        have hcc : ∀ {α β : Type} (h : α = β) (a : α), cast h.symm (cast h a) = a := by
          intro α β h a; cases h; rfl
        exact hcc _ true
      refine ⟨(hW' k).toFun bt, ?_, ?_, ?_⟩
      · have h1 := congrArg (fun m => (m k).toFun bt) hh1
        dsimp only [ConnectiveCat, ZPtdCat, uW] at h1
        rw [dif_pos rfl] at h1; dsimp only at h1; rw [hbt] at h1
        exact h1
      · have h2 := congrArg (fun m => (m k).toFun bt) hh2
        dsimp only [ConnectiveCat, ZPtdCat, vW] at h2
        rw [dif_pos rfl] at h2; dsimp only at h2; rw [hbt] at h2
        exact h2
      · intro z' hz1 hz2
        let hW'' : ZPtdCat.Hom W (DP.obj n).1 := fun j =>
          if hjk : j = k then
            ⟨fun b => if (cast (by dsimp [W]; rw [if_pos hjk]) b : Bool) then cast (by rw [hjk]) z' else ((DP.obj n).1 j).pt, by
              have hpt : (cast (by dsimp [W]; rw [if_pos hjk]) (W j).pt : Bool) = false := by
                subst hjk
                have hWpt : ∀ (P : PtdSet) (h : P = ⟨Bool, false⟩), (cast (congrArg PtdSet.Carrier h) P.pt : Bool) = false := by
                  intro P h; cases h; rfl
                exact hWpt (W j) (by dsimp [W]; rw [if_pos rfl])
              rw [hpt]; rfl⟩
          else ⟨fun _ => ((DP.obj n).1 j).pt, rfl⟩
        have hEq : hW'' = hW' := hhuniq hW''
          (funext fun j => ptdHom_ext fun b => by
            dsimp only [ConnectiveCat, ZPtdCat, hW'', uW]
            by_cases hjk : j = k
            · rw [dif_pos hjk, dif_pos hjk]; subst hjk; dsimp only
              cases (cast (by dsimp [W]; rw [if_pos rfl]) b : Bool)
              · exact (p₁.comp n j).map_pt
              · exact hz1
            · rw [dif_neg hjk, dif_neg hjk]; exact (p₁.comp n j).map_pt)
          (funext fun j => ptdHom_ext fun b => by
            dsimp only [ConnectiveCat, ZPtdCat, hW'', vW]
            by_cases hjk : j = k
            · rw [dif_pos hjk, dif_pos hjk]; subst hjk; dsimp only
              cases (cast (by dsimp [W]; rw [if_pos rfl]) b : Bool)
              · exact (p₂.comp n j).map_pt
              · exact hz2
            · rw [dif_neg hjk, dif_neg hjk]; exact (p₂.comp n j).map_pt)
        have h3 := congrArg (fun m => (m k).toFun bt) hEq
        dsimp only [hW''] at h3
        rw [dif_pos rfl] at h3
        dsimp only at h3
        rw [hbt] at h3
        exact h3
  -- Cast helpers for dependent stage indices
  have hNatCast : ∀ {D₁ D₂ : SeqDiag (ConnectiveCat ZPtdTStruct)} (α : SeqNat D₁ D₂)
      (k : Int) {m1 m2 : Nat} (hm : m1 = m2) (x : ((D₁.obj m1).1 k).Carrier),
      (α.comp m2 k).toFun (cast (by rw [hm]) x) = cast (by rw [hm]) ((α.comp m1 k).toFun x) := by
    intro D₁ D₂ α k m1 m2 hm x; cases hm; rfl
  have hLegCast : ∀ {D : SeqDiag (ConnectiveCat ZPtdTStruct)} {L : (ConnectiveCat ZPtdTStruct).Obj}
      (c : SeqCocone D L) (k : Int) {m1 m2 : Nat} (hm : m1 = m2) (x : ((D.obj m1).1 k).Carrier),
      (c.leg m2 k).toFun (cast (by rw [hm]) x) = (c.leg m1 k).toFun x := by
    intro D L c k m1 m2 hm x; cases hm; rfl
  have hIterCast : ∀ (D : SeqDiag ZPtdCat.toCat) (k : Int) {m1 m2 : Nat} (hm : m1 = m2)
      (d : Nat) (x : (D.obj m1 k).Carrier),
      iterStep D k m2 d (cast (by rw [hm]) x) = cast (by rw [hm]) (iterStep D k m1 d x) := by
    intro D k m1 m2 hm d x; cases hm; rfl
  have hCastTrans : ∀ {α β γ : Type} (h1 : α = β) (h2 : β = γ) (x : α),
      cast h2 (cast h1 x) = cast (h1.trans h2) x := by
    intro α β γ h1 h2 x; cases h1; cases h2; rfl
  have hCastInj : ∀ {α β : Type} (h : α = β) {x y : α}, cast h x = cast h y → x = y := by
    intro α β h x y hxy; cases h; exact hxy
  -- Now prove the pullback universal property for `LP`!
  refine ⟨hsq, ?_⟩
  intro W u v huv
  -- For each `k` and `w : (W.1 k).Carrier`, lift `eX.hom k (u k w)` and `eY.hom k (v k w)` to a common stage `N`
  have hElem : ∀ (k : Int) (w : (W.1 k).Carrier),
      ∃ z : (LP.1 k).Carrier, (p₁L k).toFun z = (u k).toFun w ∧ (p₂L k).toFun z = (v k).toFun w := by
    intro k w
    obtain ⟨⟨nx, x⟩, hx⟩ := Quotient.exists_rep ((eX.hom k).toFun ((u k).toFun w))
    obtain ⟨⟨ny, y⟩, hy⟩ := Quotient.exists_rep ((eY.hom k).toFun ((v k).toFun w))
    -- `fL (u w) = gL (v w)` implies `⟦⟨nx, f nx x⟩⟧ = ⟦⟨ny, g ny y⟩⟧` in `zPtdColimObj (fDiag DZ)`
    have hfx : (eZ.hom k).toFun ((fL k).toFun ((u k).toFun w)) =
        Quotient.mk _ ⟨nx, (f.comp nx k).toFun x⟩ := by
      have hu_eq : (u k).toFun w = (cX.leg nx k).toFun x := by
        have h1 := congrArg (eX.inv k).toFun hx
        have h2 : (eX.inv k).toFun ((eX.hom k).toFun ((u k).toFun w)) = (u k).toFun w :=
          congrArg (fun m => (m k).toFun ((u k).toFun w)) eX.inv_hom
        have h3 : (eX.inv k).toFun (Quotient.mk _ ⟨nx, x⟩) = (cX.leg nx k).toFun x :=
          congrArg (fun m => (m k).toFun x) (heXi nx)
        rw [h2, h3] at h1; exact h1.symm
      rw [hu_eq]
      have h4 := congrArg (fun m => (m k).toFun x) (hfL nx)
      dsimp [ConnectiveCat, ZPtdCat] at h4
      rw [h4]
      exact congrArg (fun m => (m k).toFun ((f.comp nx k).toFun x)) (heZh nx)
    have hgy : (eZ.hom k).toFun ((gL k).toFun ((v k).toFun w)) =
        Quotient.mk _ ⟨ny, (g.comp ny k).toFun y⟩ := by
      have hv_eq : (v k).toFun w = (cY.leg ny k).toFun y := by
        have h1 := congrArg (eY.inv k).toFun hy
        have h2 : (eY.inv k).toFun ((eY.hom k).toFun ((v k).toFun w)) = (v k).toFun w :=
          congrArg (fun m => (m k).toFun ((v k).toFun w)) eY.inv_hom
        have h3 : (eY.inv k).toFun (Quotient.mk _ ⟨ny, y⟩) = (cY.leg ny k).toFun y :=
          congrArg (fun m => (m k).toFun y) (heYi ny)
        rw [h2, h3] at h1; exact h1.symm
      rw [hv_eq]
      have h4 := congrArg (fun m => (m k).toFun y) (hgL ny)
      dsimp [ConnectiveCat, ZPtdCat] at h4
      rw [h4]
      exact congrArg (fun m => (m k).toFun ((g.comp ny k).toFun y)) (heZh ny)
    have hfg_eq : (fL k).toFun ((u k).toFun w) = (gL k).toFun ((v k).toFun w) :=
      congrArg (fun m => (m k).toFun w) huv
    have hQeq : (Quotient.mk _ ⟨nx, (f.comp nx k).toFun x⟩ : (zPtdColimObj (fDiag DZ) k).Carrier) =
        Quotient.mk _ ⟨ny, (g.comp ny k).toFun y⟩ := by
      rw [← hfx, ← hgy, hfg_eq]
    obtain ⟨dx, dy, hnd, hval⟩ := Quotient.exact hQeq
    dsimp only at hnd hval
    let N := ny + dy
    let xN : ((DX.obj N).1 k).Carrier := cast (by rw [hnd]) (iterStep (fDiag DX) k nx dx x)
    let yN : ((DY.obj N).1 k).Carrier := iterStep (fDiag DY) k ny dy y
    have hfNyN : (f.comp N k).toFun xN = (g.comp N k).toFun yN := by
      dsimp [xN, yN]
      rw [hNatCast f k hnd, hIterNat f k nx dx x, hIterNat g k ny dy y]
      exact hval
    obtain ⟨zN, hz1, hz2, _⟩ := hPbPt N k xN yN hfNyN
    refine ⟨(cP.leg N k).toFun zN, ?_, ?_⟩
    · have hp1 := congrArg (fun m => (m k).toFun zN) (hp₁L N)
      dsimp [ConnectiveCat, ZPtdCat] at hp1
      rw [hp1, hz1]
      have h1 : (eX.inv k).toFun ((eX.hom k).toFun ((u k).toFun w)) = (u k).toFun w :=
        congrArg (fun m => (m k).toFun ((u k).toFun w)) eX.inv_hom
      rw [← h1, ← hx]
      have h3 : (eX.inv k).toFun (Quotient.mk _ ⟨nx, x⟩) = (cX.leg nx k).toFun x :=
        congrArg (fun m => (m k).toFun x) (heXi nx)
      rw [h3]
      dsimp [xN]
      rw [hLegCast cX k hnd]
      exact iterStep_leg (fCoc cX) k nx dx x
    · have hp2 := congrArg (fun m => (m k).toFun zN) (hp₂L N)
      dsimp [ConnectiveCat, ZPtdCat] at hp2
      rw [hp2, hz2]
      have h1 : (eY.inv k).toFun ((eY.hom k).toFun ((v k).toFun w)) = (v k).toFun w :=
        congrArg (fun m => (m k).toFun ((v k).toFun w)) eY.inv_hom
      rw [← h1, ← hy]
      have h3 : (eY.inv k).toFun (Quotient.mk _ ⟨ny, y⟩) = (cY.leg ny k).toFun y :=
        congrArg (fun m => (m k).toFun y) (heYi ny)
      rw [h3]
      exact iterStep_leg (fCoc cY) k ny dy y
  -- Uniqueness of elements in `LP.1 k` with given projections
  have hElemUniq : ∀ (k : Int) (z1 z2 : (LP.1 k).Carrier),
      (p₁L k).toFun z1 = (p₁L k).toFun z2 → (p₂L k).toFun z1 = (p₂L k).toFun z2 → z1 = z2 := by
    intro k z1 z2 h1 h2
    obtain ⟨⟨n1, a1⟩, ha1⟩ := Quotient.exists_rep ((eP.hom k).toFun z1)
    obtain ⟨⟨n2, a2⟩, ha2⟩ := Quotient.exists_rep ((eP.hom k).toFun z2)
    have hz1 : z1 = (cP.leg n1 k).toFun a1 := by
      have h := congrArg (eP.inv k).toFun ha1
      have hi : (eP.inv k).toFun ((eP.hom k).toFun z1) = z1 :=
        congrArg (fun m => (m k).toFun z1) eP.inv_hom
      have hl : (eP.inv k).toFun (Quotient.mk _ ⟨n1, a1⟩) = (cP.leg n1 k).toFun a1 :=
        congrArg (fun m => (m k).toFun a1) (hePi n1)
      rw [hi, hl] at h; exact h.symm
    have hz2 : z2 = (cP.leg n2 k).toFun a2 := by
      have h := congrArg (eP.inv k).toFun ha2
      have hi : (eP.inv k).toFun ((eP.hom k).toFun z2) = z2 :=
        congrArg (fun m => (m k).toFun z2) eP.inv_hom
      have hl : (eP.inv k).toFun (Quotient.mk _ ⟨n2, a2⟩) = (cP.leg n2 k).toFun a2 :=
        congrArg (fun m => (m k).toFun a2) (hePi n2)
      rw [hi, hl] at h; exact h.symm
    -- Projections agree in `zPtdColimObj (fDiag DX)` and `zPtdColimObj (fDiag DY)`
    have hq1 : (Quotient.mk _ ⟨n1, (p₁.comp n1 k).toFun a1⟩ : (zPtdColimObj (fDiag DX) k).Carrier) =
        Quotient.mk _ ⟨n2, (p₁.comp n2 k).toFun a2⟩ := by
      have hl1 : (eX.hom k).toFun ((p₁L k).toFun z1) = Quotient.mk _ ⟨n1, (p₁.comp n1 k).toFun a1⟩ := by
        rw [hz1]
        have hp := congrArg (fun m => (m k).toFun a1) (hp₁L n1)
        dsimp [ConnectiveCat, ZPtdCat] at hp; rw [hp]
        exact congrArg (fun m => (m k).toFun ((p₁.comp n1 k).toFun a1)) (heXh n1)
      have hl2 : (eX.hom k).toFun ((p₁L k).toFun z2) = Quotient.mk _ ⟨n2, (p₁.comp n2 k).toFun a2⟩ := by
        rw [hz2]
        have hp := congrArg (fun m => (m k).toFun a2) (hp₁L n2)
        dsimp [ConnectiveCat, ZPtdCat] at hp; rw [hp]
        exact congrArg (fun m => (m k).toFun ((p₁.comp n2 k).toFun a2)) (heXh n2)
      rw [← hl1, ← hl2, h1]
    have hq2 : (Quotient.mk _ ⟨n1, (p₂.comp n1 k).toFun a1⟩ : (zPtdColimObj (fDiag DY) k).Carrier) =
        Quotient.mk _ ⟨n2, (p₂.comp n2 k).toFun a2⟩ := by
      have hl1 : (eY.hom k).toFun ((p₂L k).toFun z1) = Quotient.mk _ ⟨n1, (p₂.comp n1 k).toFun a1⟩ := by
        rw [hz1]
        have hp := congrArg (fun m => (m k).toFun a1) (hp₂L n1)
        dsimp [ConnectiveCat, ZPtdCat] at hp; rw [hp]
        exact congrArg (fun m => (m k).toFun ((p₂.comp n1 k).toFun a1)) (heYh n1)
      have hl2 : (eY.hom k).toFun ((p₂L k).toFun z2) = Quotient.mk _ ⟨n2, (p₂.comp n2 k).toFun a2⟩ := by
        rw [hz2]
        have hp := congrArg (fun m => (m k).toFun a2) (hp₂L n2)
        dsimp [ConnectiveCat, ZPtdCat] at hp; rw [hp]
        exact congrArg (fun m => (m k).toFun ((p₂.comp n2 k).toFun a2)) (heYh n2)
      rw [← hl1, ← hl2, h2]
    obtain ⟨dx1, dx2, hnx, hvalx⟩ := Quotient.exact hq1
    obtain ⟨dy1, dy2, hny, hvaly⟩ := Quotient.exact hq2
    dsimp only at hnx hvalx hny hvaly
    -- Common stage `N = n2 + (dx2 + dy2)`
    let N := n2 + (dx2 + dy2)
    have hN1 : n1 + (dx1 + dy2) = N := by omega
    let b1 : ((DP.obj N).1 k).Carrier := cast (by rw [hN1]) (iterStep (fDiag DP) k n1 (dx1 + dy2) a1)
    let b2 : ((DP.obj N).1 k).Carrier := iterStep (fDiag DP) k n2 (dx2 + dy2) a2
    have hb12_p1 : (p₁.comp N k).toFun b1 = (p₁.comp N k).toFun b2 := by
      dsimp [b1, b2]
      rw [hNatCast p₁ k hN1, hIterNat p₁ k n1 (dx1 + dy2) a1, hIterNat p₁ k n2 (dx2 + dy2) a2]
      apply hCastInj (by rw [Nat.add_assoc] : ((DX.obj (n2 + (dx2 + dy2))).1 k).Carrier = ((DX.obj (n2 + dx2 + dy2)).1 k).Carrier)
      rw [← iterStep_add (fDiag DX) k n2 dx2 dy2, ← hvalx, hIterCast (fDiag DX) k hnx,
        iterStep_add (fDiag DX) k n1 dx1 dy2, hCastTrans, hCastTrans]
    have hb12_p2 : (p₂.comp N k).toFun b1 = (p₂.comp N k).toFun b2 := by
      have hd1eq : dx1 + dy2 = dy1 + dx2 := by omega
      have hd2eq : dx2 + dy2 = dy2 + dx2 := Nat.add_comm dx2 dy2
      have hIterEq : ∀ (D : SeqDiag ZPtdCat.toCat) (k : Int) (n : Nat) {d1 d2 : Nat} (hd : d1 = d2)
          (x : (D.obj n k).Carrier),
          iterStep D k n d1 x = cast (by rw [hd]) (iterStep D k n d2 x) := by
        intro D k n d1 d2 hd x; cases hd; rfl
      dsimp [b1, b2]
      rw [hNatCast p₂ k hN1, hIterNat p₂ k n1 (dx1 + dy2) a1, hIterNat p₂ k n2 (dx2 + dy2) a2]
      rw [hIterEq (fDiag DY) k n1 hd1eq, hIterEq (fDiag DY) k n2 hd2eq, hCastTrans]
      apply hCastInj (by rw [hd2eq] : ((DY.obj (n2 + (dx2 + dy2))).1 k).Carrier = ((DY.obj (n2 + (dy2 + dx2))).1 k).Carrier)
      rw [hCastTrans, hCastTrans]
      apply hCastInj (by rw [Nat.add_assoc] : ((DY.obj (n2 + (dy2 + dx2))).1 k).Carrier = ((DY.obj (n2 + dy2 + dx2)).1 k).Carrier)
      rw [hCastTrans, hCastTrans]
      have hEq1 : cast (by rw [Nat.add_assoc] : ((DY.obj (n2 + (dy2 + dx2))).1 k).Carrier = ((DY.obj (n2 + dy2 + dx2)).1 k).Carrier)
          (iterStep (fDiag DY) k n2 (dy2 + dx2) ((p₂.comp n2 k).toFun a2)) =
          iterStep (fDiag DY) k (n2 + dy2) dx2 (iterStep (fDiag DY) k n2 dy2 ((p₂.comp n2 k).toFun a2)) :=
        (iterStep_add (fDiag DY) k n2 dy2 dx2 _).symm
      rw [hEq1, ← hvaly, hIterCast (fDiag DY) k hny, iterStep_add (fDiag DY) k n1 dy1 dx2, hCastTrans]
    have hfb : (f.comp N k).toFun ((p₁.comp N k).toFun b2) = (g.comp N k).toFun ((p₂.comp N k).toFun b2) :=
      congrArg (fun m => (m k).toFun b2) (hpb N).1
    obtain ⟨_, _, _, huniqN⟩ := hPbPt N k ((p₁.comp N k).toFun b2) ((p₂.comp N k).toFun b2) hfb
    have hbEq : b1 = b2 := (huniqN b1 hb12_p1 hb12_p2).trans (huniqN b2 rfl rfl).symm
    have h1leg : z1 = (cP.leg N k).toFun b1 := by
      rw [hz1]; dsimp [b1]
      rw [hLegCast cP k hN1]
      exact (iterStep_leg (fCoc cP) k n1 (dx1 + dy2) a1).symm
    have h2leg : z2 = (cP.leg N k).toFun b2 := by
      rw [hz2]; dsimp [b2]
      exact (iterStep_leg (fCoc cP) k n2 (dx2 + dy2) a2).symm
    rw [h1leg, h2leg, hbEq]
  -- Build the unique morphism `h : W → LP` using `Classical.choose` on `hElem`
  let h : ZPtdCat.Hom W.1 LP.1 := fun k =>
    { toFun := fun w => Classical.choose (hElem k w)
      map_pt := by
        apply hElemUniq k _ (LP.1 k).pt
        · rw [(Classical.choose_spec (hElem k (W.1 k).pt)).1, (u k).map_pt, (p₁L k).map_pt]
        · rw [(Classical.choose_spec (hElem k (W.1 k).pt)).2, (v k).map_pt, (p₂L k).map_pt] }
  refine ⟨h, ?_, ?_, ?_⟩
  · funext k; apply ptdHom_ext; intro w
    exact (Classical.choose_spec (hElem k w)).1
  · funext k; apply ptdHom_ext; intro w
    exact (Classical.choose_spec (hElem k w)).2
  · intro h' hh'1 hh'2
    funext k; apply ptdHom_ext; intro w
    apply hElemUniq k
    · exact (congrArg (fun m => (m k).toFun w) hh'1).trans
        (Classical.choose_spec (hElem k w)).1.symm
    · exact (congrArg (fun m => (m k).toFun w) hh'2).trans
        (Classical.choose_spec (hElem k w)).2.symm

end OMA.S_mo_421860

theorem OMA.solution : type_of% @OMA.S_mo_421860.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.S_mo_421860.topos_collapse
  · intro C S T
    exact ⟨fun X Y => OMA.S_mo_421860.autoEquiv_mapF_ff S X.1 Y.1,
      OMA.S_mo_421860.conn_closed_seqColimit T,
      OMA.S_mo_421860.truncM1_preserves_seqColimit T⟩
  · have hcol := OMA.S_mo_421860.topos_collapse
      OMA.S_mo_421860.ZPtdCat OMA.S_mo_421860.ZPtdShift OMA.S_mo_421860.ZPtdTStruct
    refine ⟨OMA.S_mo_421860.ZPtdCat, OMA.S_mo_421860.ZPtdShift, OMA.S_mo_421860.ZPtdTStruct,
      OMA.S_mo_421860.zPtd_conn_nontrivial,
      fun h => OMA.S_mo_421860.zPtd_conn_nontrivial (hcol.2.1.mp h),
      fun h => OMA.S_mo_421860.zPtd_conn_nontrivial (hcol.2.2.1.mp h),
      fun h => OMA.S_mo_421860.zPtd_conn_nontrivial (hcol.2.2.2.mp h),
      OMA.S_mo_421860.zPtd_hasSeqColimits,
      OMA.S_mo_421860.zPtd_seqColimitCompatible,
      OMA.S_mo_421860.zPtd_seqColimitsPreservePullbacks⟩
