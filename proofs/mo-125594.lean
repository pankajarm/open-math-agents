import OMAStatements.S_mo_125594

namespace OMA_mo_125594

open OMA.S_mo_125594

private lemma sieve_ext {E : SmallCat} {c : E.Obj} {S T : Sieve E c}
    (h : ∀ {x} (f : E.Hom x c), S.mem f ↔ T.mem f) : S = T := by
  cases S with | mk m1 d1 =>
  cases T with | mk m2 d2 =>
  have hm : @m1 = @m2 := by
    funext x f
    exact propext (h f)
  subst hm
  rfl

private lemma totalHom_ext {D : SmallCat} {C : InternalCat D} {x y : (totalCat C).Obj}
    {f g : (totalCat C).Hom x y} (hb : f.base = g.base) (hf : f.fib = g.fib) : f = g := by
  cases f; cases g; cases hb; cases hf; rfl

private lemma part1 {D : SmallCat} {K : GrothendieckTopology D} {C : InternalCat D}
    {J : GrothendieckTopology (totalCat C)} (hlift : HasCoveringLifting C K J)
    (d : D.Obj) (c : C.Obj0 d) (S : Sieve D d) (hS : K.covers d S) :
    J.covers ⟨d, c⟩ (projPullbackSieve C c S) := by
  obtain ⟨R, hR, hRS⟩ := hlift d c S hS
  refine J.transitive R (projPullbackSieve C c S) hR ?_
  intro x h hh
  have htop : (projPullbackSieve C c S).pullback h = Sieve.top (totalCat C) x := by
    apply sieve_ext
    intro y g
    constructor
    · intro _; trivial
    · intro _
      exact S.downward g.base h.base (hRS h hh)
  rw [htop]
  exact J.top_mem x

-- Transport helpers for InternalPresheaf / Presheaf bijection
private lemma eq_rec_map {E : SmallCat} (P : Presheaf E) {x x' y : E.Obj}
    (hx : x = x') (f : E.Hom x y) (a : P.val y) :
    hx ▸ P.map f a = P.map (hx ▸ f) a := by
  subst hx; rfl

private lemma eq_rec_map_cod {E : SmallCat} (P : Presheaf E) {x y y' : E.Obj}
    (hy : y = y') (f : E.Hom x y) (a : P.val y') :
    P.map f (hy.symm ▸ a) = P.map (hy ▸ f) a := by
  subst hy; rfl

private lemma totalCat_map_eq_rec {D : SmallCat} {C : InternalCat D} (P : Presheaf (totalCat C))
    {d : D.Obj} {c1 c2 : C.Obj0 d} (hc : c1 = c2) {y : (totalCat C).Obj}
    (f : (totalCat C).Hom ⟨d, c1⟩ y) (a : P.val y) :
    hc ▸ P.map f a =
      P.map (show (totalCat C).Hom ⟨d, c2⟩ y from
        { base := f.base, fib := f.fib, dom_eq := f.dom_eq.trans hc, cod_eq := f.cod_eq }) a := by
  subst hc; rfl

private lemma totalCat_map_eq_rec_cod {D : SmallCat} {C : InternalCat D} (P : Presheaf (totalCat C))
    {d : D.Obj} {c1 c2 : C.Obj0 d} (hc : c1 = c2) {x : (totalCat C).Obj}
    (f : (totalCat C).Hom x ⟨d, c1⟩) (a : P.val ⟨d, c2⟩) :
    P.map f (hc.symm ▸ a) =
      P.map (show (totalCat C).Hom x ⟨d, c2⟩ from
        { base := f.base, fib := f.fib, dom_eq := f.dom_eq,
          cod_eq := f.cod_eq.trans (congrArg (C.actObj f.base) hc) }) a := by
  subst hc; rfl

private def toInt {D : SmallCat} {C : InternalCat D} (P : Presheaf (totalCat C)) :
    InternalPresheaf C where
  val d c := P.val ⟨d, c⟩
  resBase {d' d} u {c} x := P.map (cartesianLift C u c) x
  resVert {d} α x := P.map (verticalMor C α) x
  resBase_id {d} {c} x := by
    refine (totalCat_map_eq_rec P (C.actObj_id c) (cartesianLift C (D.id d) c) x).trans
      ((congrArg (fun k => P.map k x) ?_).trans (P.map_id x))
    apply totalHom_ext
    · rfl
    · simp [totalCat, cartesianLift, C.actObj_id]
  resBase_comp {d'' d' d} u v {c} x := by
    refine (totalCat_map_eq_rec P (C.actObj_comp u v c) (cartesianLift C (D.comp u v) c) x).trans
      ((congrArg (fun k => P.map k x) ?_).trans
        (P.map_comp (cartesianLift C u (C.actObj v c)) (cartesianLift C v c) x))
    apply totalHom_ext
    · rfl
    · simp only [totalCat, cartesianLift, C.actObj_comp, C.actMor_idMor]
      have h := C.idMor_compMor (C.idMor (C.actObj u (C.actObj v c)))
      simpa [C.dom_idMor] using h.symm
  resVert_id {d} c x := by
    let f1 : (totalCat C).Hom ⟨d, C.dom (C.idMor c)⟩ ⟨d, c⟩ :=
      { base := (verticalMor C (C.idMor c)).base, fib := (verticalMor C (C.idMor c)).fib,
        dom_eq := (verticalMor C (C.idMor c)).dom_eq,
        cod_eq := (verticalMor C (C.idMor c)).cod_eq.trans
          (congrArg (C.actObj (verticalMor C (C.idMor c)).base) (C.cod_idMor c)) }
    let f2 : (totalCat C).Hom ⟨d, c⟩ ⟨d, c⟩ :=
      { base := f1.base, fib := f1.fib, dom_eq := f1.dom_eq.trans (C.dom_idMor c), cod_eq := f1.cod_eq }
    have hstep1 : C.dom_idMor c ▸ P.map (verticalMor C (C.idMor c)) ((C.cod_idMor c).symm ▸ x) =
        P.map f2 x := by
      rw [totalCat_map_eq_rec_cod P (C.cod_idMor c) (verticalMor C (C.idMor c)) x]
      exact totalCat_map_eq_rec P (C.dom_idMor c) f1 x
    exact hstep1.trans ((congrArg (fun k => P.map k x) (totalHom_ext rfl rfl)).trans (P.map_id x))
  resVert_comp {d} α β h x := by
    let f1 : (totalCat C).Hom ⟨d, C.dom (C.compMor α β h)⟩ ⟨d, C.cod β⟩ :=
      { base := (verticalMor C (C.compMor α β h)).base,
        fib := (verticalMor C (C.compMor α β h)).fib,
        dom_eq := (verticalMor C (C.compMor α β h)).dom_eq,
        cod_eq := (verticalMor C (C.compMor α β h)).cod_eq.trans
          (congrArg (C.actObj (verticalMor C (C.compMor α β h)).base) (C.cod_compMor α β h)) }
    let f2 : (totalCat C).Hom ⟨d, C.dom α⟩ ⟨d, C.cod β⟩ :=
      { base := f1.base, fib := f1.fib, dom_eq := f1.dom_eq.trans (C.dom_compMor α β h), cod_eq := f1.cod_eq }
    let g1 : (totalCat C).Hom ⟨d, C.dom α⟩ ⟨d, C.dom β⟩ :=
      { base := (verticalMor C α).base, fib := (verticalMor C α).fib,
        dom_eq := (verticalMor C α).dom_eq,
        cod_eq := (verticalMor C α).cod_eq.trans (congrArg (C.actObj (verticalMor C α).base) h) }
    have hL : C.dom_compMor α β h ▸
        P.map (verticalMor C (C.compMor α β h)) ((C.cod_compMor α β h).symm ▸ x) = P.map f2 x := by
      rw [totalCat_map_eq_rec_cod P (C.cod_compMor α β h) (verticalMor C (C.compMor α β h)) x]
      exact totalCat_map_eq_rec P (C.dom_compMor α β h) f1 x
    have hR : P.map (verticalMor C α) (h.symm ▸ P.map (verticalMor C β) x) =
        P.map g1 (P.map (verticalMor C β) x) :=
      totalCat_map_eq_rec_cod P h (verticalMor C α) (P.map (verticalMor C β) x)
    refine hL.trans ((congrArg (fun k => P.map k x) ?_).trans
      ((P.map_comp g1 (verticalMor C β) x).trans hR.symm))
    apply totalHom_ext (D.id_comp (D.id d)).symm
    simp only [totalCat, f2, f1, g1, verticalMor, C.actMor_id]
  resBase_resVert {d' d} u α x := by
    let f1 : (totalCat C).Hom ⟨d', C.dom (C.actMor u α)⟩ ⟨d', C.actObj u (C.cod α)⟩ :=
      { base := (verticalMor C (C.actMor u α)).base,
        fib := (verticalMor C (C.actMor u α)).fib,
        dom_eq := (verticalMor C (C.actMor u α)).dom_eq,
        cod_eq := (verticalMor C (C.actMor u α)).cod_eq.trans
          (congrArg (C.actObj (verticalMor C (C.actMor u α)).base) (C.cod_actMor u α)) }
    let f2 : (totalCat C).Hom ⟨d', C.actObj u (C.dom α)⟩ ⟨d', C.actObj u (C.cod α)⟩ :=
      { base := f1.base, fib := f1.fib, dom_eq := f1.dom_eq.trans (C.dom_actMor u α), cod_eq := f1.cod_eq }
    have hstep1 : (C.dom_actMor u α) ▸
        P.map (verticalMor C (C.actMor u α)) ((C.cod_actMor u α).symm ▸ P.map (cartesianLift C u (C.cod α)) x) =
        P.map f2 (P.map (cartesianLift C u (C.cod α)) x) := by
      rw [totalCat_map_eq_rec_cod P (C.cod_actMor u α) (verticalMor C (C.actMor u α)) _]
      exact totalCat_map_eq_rec P (C.dom_actMor u α) f1 (P.map (cartesianLift C u (C.cod α)) x)
    refine hstep1.trans ((P.map_comp f2 (cartesianLift C u (C.cod α)) x).symm.trans
      ((congrArg (fun k => P.map k x) ?_).trans (P.map_comp (cartesianLift C u (C.dom α)) (verticalMor C α) x)))
    apply totalHom_ext
    · simp only [totalCat, f2, f1, verticalMor, cartesianLift]
      rw [D.id_comp, D.comp_id]
    · simp only [totalCat, f2, f1, verticalMor, cartesianLift]
      have h1 : C.compMor (C.actMor u α) (C.actMor (D.id d') (C.idMor (C.actObj u (C.cod α))))
          (by rw [C.cod_actMor, C.dom_actMor, C.dom_idMor, C.actObj_id]) = C.actMor u α := by
        have hact : C.actMor (D.id d') (C.idMor (C.actObj u (C.cod α))) =
            C.idMor (C.cod (C.actMor u α)) := by
          rw [C.actMor_id, C.cod_actMor]
        simpa [hact] using C.compMor_idMor (C.actMor u α)
      have h2 : C.compMor (C.idMor (C.actObj u (C.dom α))) (C.actMor u α)
          (by rw [C.cod_idMor, C.dom_actMor]) = C.actMor u α := by
        have hdom : C.actObj u (C.dom α) = C.dom (C.actMor u α) := (C.dom_actMor u α).symm
        simpa [hdom] using C.idMor_compMor (C.actMor u α)
      rw [h1, h2]

private lemma eq_rec_resVert_congr {D : SmallCat} {C : InternalCat D} (Q : InternalPresheaf C)
    {d : D.Obj} {α β : C.Mor1 d} (h : α = β) {c1 c2 : C.Obj0 d}
    (hd1 : C.dom α = c1) (hd2 : C.dom β = c1)
    (hc1 : C.cod α = c2) (hc2 : C.cod β = c2) (x : Q.val d c2) :
    hd1 ▸ Q.resVert α (hc1.symm ▸ x) = hd2 ▸ Q.resVert β (hc2.symm ▸ x) := by
  subst h; rfl

private lemma eq_rec_resBase_congr {D : SmallCat} {C : InternalCat D} (Q : InternalPresheaf C)
    {d' d : D.Obj} {u v : D.Hom d' d} (h : u = v) {c : C.Obj0 d} {c' : C.Obj0 d'}
    (h1 : C.actObj u c = c') (h2 : C.actObj v c = c') (x : Q.val d c) :
    h1 ▸ Q.resBase u x = h2 ▸ Q.resBase v x := by
  subst h; rfl

private lemma eq_rec_symm_cancel {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    h.symm ▸ (h ▸ x) = x := by
  subst h; rfl

private lemma eq_rec_trans {α : Sort*} {P : α → Sort*} {a b c : α} (h1 : a = b) (h2 : b = c)
    (x : P a) : h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  subst h1; subst h2; rfl

private lemma resBase_eq_rec {D : SmallCat} {C : InternalCat D} (Q : InternalPresheaf C)
    {d' d : D.Obj} (u : D.Hom d' d) {c1 c2 : C.Obj0 d} (hc : c1 = c2) (x : Q.val d c1) :
    Q.resBase u (hc ▸ x) = congrArg (C.actObj u) hc ▸ Q.resBase u x := by
  subst hc; rfl

private def fromInt {D : SmallCat} {C : InternalCat D} (Q : InternalPresheaf C) :
    Presheaf (totalCat C) where
  val x := Q.val x.1 x.2
  map {x y} g a := g.dom_eq ▸ Q.resVert g.fib (g.cod_eq.symm ▸ Q.resBase g.base a)
  map_id {x} a := by
    cases x with | mk d c =>
    dsimp only [totalCat]
    have hbase : ((C.cod_idMor c).trans (C.actObj_id c).symm).symm ▸ Q.resBase (D.id d) a =
        (C.cod_idMor c).symm ▸ a := by
      rw [← eq_rec_trans (C.actObj_id c) (C.cod_idMor c).symm, Q.resBase_id a]
    rw [hbase]
    exact Q.resVert_id c a
  map_comp {x y z} f g a := by
    cases x with | mk dx cx =>
    cases y with | mk dy cy =>
    cases z with | mk dz cz =>
    cases f with | mk bf mf hdf hcf =>
    cases g with | mk bg mg hdg hcg =>
    dsimp only [totalCat] at hdf hcf hdg hcg ⊢
    have hcomp_cod : C.cod (C.compMor mf (C.actMor bf mg) (by rw [hcf, C.dom_actMor, hdg])) =
        C.actObj (D.comp bf bg) cz := by
      rw [C.cod_compMor, C.cod_actMor, hcg, C.actObj_comp]
    have hbase : hcomp_cod.symm ▸ Q.resBase (D.comp bf bg) a =
        (C.cod_compMor mf (C.actMor bf mg) (by rw [hcf, C.dom_actMor, hdg])).symm ▸
          ((C.cod_actMor bf mg).symm ▸
            Q.resBase bf (hcg.symm ▸ Q.resBase bg a)) := by
      rw [resBase_eq_rec Q bf hcg.symm (Q.resBase bg a), eq_rec_trans, eq_rec_trans,
          ← Q.resBase_comp bf bg a, eq_rec_trans]
    rw [hbase]
    have hvc := Q.resVert_comp mf (C.actMor bf mg) (by rw [hcf, C.dom_actMor, hdg])
      ((C.cod_actMor bf mg).symm ▸ Q.resBase bf (hcg.symm ▸ Q.resBase bg a))
    rw [← eq_rec_trans (C.dom_compMor mf (C.actMor bf mg) _) hdf, hvc]
    have hinner : (show C.cod mf = C.dom (C.actMor bf mg) by rw [hcf, C.dom_actMor, hdg]).symm ▸
        Q.resVert (C.actMor bf mg) ((C.cod_actMor bf mg).symm ▸ Q.resBase bf (hcg.symm ▸ Q.resBase bg a)) =
        hcf.symm ▸ Q.resBase bf (hdg ▸ Q.resVert mg (hcg.symm ▸ Q.resBase bg a)) := by
      rw [resBase_eq_rec Q bf hdg (Q.resVert mg (hcg.symm ▸ Q.resBase bg a)), eq_rec_trans,
          ← Q.resBase_resVert bf mg (hcg.symm ▸ Q.resBase bg a), eq_rec_trans]
    rw [hinner]

private lemma fromInt_toInt_map {D : SmallCat} {C : InternalCat D}
    (P : Presheaf (totalCat C)) {x y : (totalCat C).Obj} (g : (totalCat C).Hom x y) (a : P.val y) :
    (fromInt (toInt P)).map g a = P.map g a := by
  cases x with | mk dx cx =>
  cases y with | mk dy cy =>
  cases g with | mk bg mg hdg hcg =>
  dsimp only [fromInt, toInt] at hdg hcg ⊢
  let f1 : (totalCat C).Hom ⟨dx, C.dom mg⟩ ⟨dx, C.actObj bg cy⟩ :=
    { base := (verticalMor C mg).base, fib := (verticalMor C mg).fib,
      dom_eq := (verticalMor C mg).dom_eq,
      cod_eq := (verticalMor C mg).cod_eq.trans (congrArg (C.actObj (verticalMor C mg).base) hcg) }
  let f2 : (totalCat C).Hom ⟨dx, cx⟩ ⟨dx, C.actObj bg cy⟩ :=
    { base := f1.base, fib := f1.fib, dom_eq := f1.dom_eq.trans hdg, cod_eq := f1.cod_eq }
  have hstep : hdg ▸ P.map (verticalMor C mg) (hcg.symm ▸ P.map (cartesianLift C bg cy) a) =
      P.map f2 (P.map (cartesianLift C bg cy) a) := by
    rw [totalCat_map_eq_rec_cod P hcg (verticalMor C mg) (P.map (cartesianLift C bg cy) a)]
    exact totalCat_map_eq_rec P hdg f1 (P.map (cartesianLift C bg cy) a)
  refine hstep.trans ((P.map_comp f2 (cartesianLift C bg cy) a).symm.trans
    (congrArg (fun k => P.map k a) ?_))
  apply totalHom_ext
  · exact D.id_comp bg
  · simp only [totalCat, f2, f1, verticalMor, cartesianLift]
    have hact : C.actMor (D.id dx) (C.idMor (C.actObj bg cy)) = C.idMor (C.cod mg) := by
      rw [C.actMor_id, hcg]
    simpa [hact] using C.compMor_idMor mg

private lemma fromInt_toInt {D : SmallCat} {C : InternalCat D} (P : Presheaf (totalCat C)) :
    fromInt (toInt P) = P := by
  cases P with | mk val map map_id map_comp =>
  dsimp only [fromInt, toInt]
  congr 1
  funext x y g a
  exact fromInt_toInt_map ⟨val, map, map_id, map_comp⟩ g a

private lemma toInt_fromInt {D : SmallCat} {C : InternalCat D} (Q : InternalPresheaf C) :
    toInt (fromInt Q) = Q := by
  cases Q with
  | mk val resBase resVert resBase_id resBase_comp resVert_id resVert_comp resBase_resVert =>
  dsimp only [toInt, fromInt]
  congr 1
  · funext d' d u c x
    exact resVert_id (C.actObj u c) (resBase u x)
  · funext d α x
    dsimp only [verticalMor]
    exact congrArg (resVert α) (resBase_id x)

private lemma sheaf_iff {D : SmallCat} {K : GrothendieckTopology D} {C : InternalCat D}
    {J : GrothendieckTopology (totalCat C)} (hlift : HasCoveringLifting C K J)
    (P : Presheaf (totalCat C)) :
    IsSheaf J P ↔ (IsBaseCartesianSheaf K (toInt P) ∧ IsInternalSheaf J (toInt P)) := by
  have hmap : ∀ {x y : (totalCat C).Obj} (g : (totalCat C).Hom x y) (a : (toInt P).val y.1 y.2),
      (g.dom_eq ▸ (toInt P).resVert g.fib (g.cod_eq.symm ▸ (toInt P).resBase g.base a) :
        (toInt P).val x.1 x.2) = P.map g a := fun g a => fromInt_toInt_map P g a
  constructor
  · intro hP
    constructor
    · intro d c S hS fam hcompat
      have hJ : J.covers ⟨d, c⟩ (projPullbackSieve C c S) := part1 hlift d c S hS
      obtain ⟨a, ha, huniq⟩ := hP ⟨d, c⟩ (projPullbackSieve C c S) hJ fam (fun g h hh => by
        rw [← hmap g (fam h hh)]; exact hcompat g h hh)
      refine ⟨a, fun h hh => ?_, fun b hb => huniq b (fun h hh => ?_)⟩
      · rw [hmap h a]; exact ha h hh
      · rw [← hmap h b]; exact hb h hh
    · intro d c R hR fam hcompat
      obtain ⟨a, ha, huniq⟩ := hP ⟨d, c⟩ R hR fam (fun g h hh => by
        rw [← hmap g (fam h hh)]; exact hcompat g h hh)
      refine ⟨a, fun h hh => ?_, fun b hb => huniq b (fun h hh => ?_)⟩
      · rw [hmap h a]; exact ha h hh
      · rw [← hmap h b]; exact hb h hh
  · rintro ⟨_, hInt⟩ ⟨d, c⟩ R hR fam hcompat
    obtain ⟨a, ha, huniq⟩ := hInt d c R hR fam (fun g h hh =>
      (hmap g (fam h hh)).trans (hcompat g h hh))
    refine ⟨a, fun h hh => (hmap h a).symm.trans (ha h hh),
      fun b hb => huniq b (fun h hh => (hmap h b).trans (hb h hh))⟩

end OMA_mo_125594

theorem OMA.solution : type_of% @OMA.S_mo_125594.main := by
  intro D K C J hlift
  refine ⟨OMA_mo_125594.part1 hlift,
    fun d' d u c R hR => J.pullback_stable R (OMA.S_mo_125594.cartesianLift C u c) hR,
    fun d α R hR => J.pullback_stable R (OMA.S_mo_125594.verticalMor C α) hR,
    OMA_mo_125594.toInt, OMA_mo_125594.fromInt,
    OMA_mo_125594.fromInt_toInt, OMA_mo_125594.toInt_fromInt,
    OMA_mo_125594.sheaf_iff hlift⟩
