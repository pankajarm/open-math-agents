import OMAStatements.S_mo_275514

namespace OMA.S_mo_275514

/-! ## Basic Group Lemmas -/

private lemma grp_mul_inv_cancel (G : Grp) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) = G.mul a (G.inv a) := by
    rw [← G.mul_assoc (G.inv (G.inv a)), G.inv_mul_cancel, G.one_mul]
  have h2 : G.mul (G.inv a) (G.mul a (G.inv a)) = G.inv a := by
    rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
  rw [h2, G.inv_mul_cancel] at h1
  exact h1.symm

private lemma grp_mul_one (G : Grp) (a : G.Carrier) : G.mul a G.one = a := by
  rw [← G.inv_mul_cancel a, ← G.mul_assoc, grp_mul_inv_cancel, G.one_mul]

private lemma grp_mul_right_cancel (G : Grp) {a b c : G.Carrier} (h : G.mul a c = G.mul b c) :
    a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, grp_mul_inv_cancel, grp_mul_one, grp_mul_one] at h1
  exact h1

private lemma grp_mul_left_cancel (G : Grp) {a b c : G.Carrier} (h : G.mul c a = G.mul c b) :
    a = b := by
  have h1 := congrArg (fun x => G.mul (G.inv c) x) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h1
  exact h1

private lemma grp_hom_map_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  apply grp_mul_right_cancel H (c := f.toFun G.one)
  rw [← f.map_mul, G.one_mul, H.one_mul]

private lemma grp_hom_map_inv {G H : Grp} (f : GrpHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply grp_mul_right_cancel H (c := f.toFun a)
  rw [← f.map_mul, G.inv_mul_cancel, grp_hom_map_one, H.inv_mul_cancel]

private lemma xor_assoc_bool (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma xor_comm_bool (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private lemma xor_self_bool (a : Bool) : xor a a = false := by
  cases a <;> rfl

/-! ## Part 1: Stage 1 (w_1 in H^1) & Möbius witness -/

private lemma bool_xor_eq_5 (a b c d e : Bool)
    (h : xor (xor c d) a = xor b e) :
    xor a b = xor (xor d e) c := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

private lemma bool_xor_eq_4 (a c d e : Bool)
    (h : a = xor (xor d e) c) :
    xor (xor c d) a = e := by
  cases a <;> cases c <;> cases d <;> cases e <;> simp_all

private lemma bool_xor_cocycle (a b c d : Bool) (h : xor d b = xor a c) :
    xor (xor a b) (xor c d) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma bool_xor_eq_3 (a b c : Bool) (h : xor a (xor b c) = false) : b = xor a c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_xor_eq_3_rev (a b c : Bool) (h : b = xor a c) : xor a (xor b c) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma part1a :
    ∀ (G : Grp) (det : GrpHom G Z2Grp), (∃ r : G.Carrier, det.toFun r = true) →
      ∀ (U : Cover) (g : CechCocycle U G),
        IsCech1Cocycle U (fun i j hij => det.toFun (g.val i j hij)) ∧
        ((∃ g' : CechCocycle U G, GaugeEquiv U G g g' ∧
            ∀ i j hij, det.toFun (g'.val i j hij) = false) ↔
          IsCech1Coboundary U (fun i j hij => det.toFun (g.val i j hij))) := by
  intro G det ⟨r, hr⟩ U g
  constructor
  · intro i j k h
    have hmul := det.map_mul (g.val i j (U.ov3_sub i j k h).1) (g.val j k (U.ov3_sub i j k h).2.1)
    rw [g.cocycle i j k h] at hmul
    exact hmul.symm
  · constructor
    · rintro ⟨g', ⟨h, hg'⟩, hdet⟩
      refine ⟨fun i => det.toFun (h i), fun i j hij => ?_⟩
      have h0 := hdet i j hij
      rw [hg' i j hij, det.map_mul, det.map_mul, grp_hom_map_inv] at h0
      change xor (det.toFun (h i)) (xor (det.toFun (g.val i j hij)) (det.toFun (h j))) = false at h0
      exact bool_xor_eq_3 _ _ _ h0
    · rintro ⟨lam, hlam⟩
      let h : U.Idx → G.Carrier := fun i => if lam i then r else G.one
      have hdet_h : ∀ i, det.toFun (h i) = lam i := by
        intro i
        dsimp only [h]
        cases lam i
        · exact grp_hom_map_one det
        · exact hr
      let g' : CechCocycle U G :=
        { val := fun i j hij => G.mul (h i) (G.mul (g.val i j hij) (G.inv (h j)))
          cocycle := fun i j k h3 => by
            rw [G.mul_assoc (h i), G.mul_assoc (g.val i j _), ← G.mul_assoc (G.inv (h j)),
                G.inv_mul_cancel, G.one_mul, ← G.mul_assoc (g.val i j _), g.cocycle i j k h3] }
      refine ⟨g', ⟨h, fun i j hij => rfl⟩, fun i j hij => ?_⟩
      change det.toFun (G.mul (h i) (G.mul (g.val i j hij) (G.inv (h j)))) = false
      rw [det.map_mul, det.map_mul, grp_hom_map_inv, hdet_h i, hdet_h j]
      change xor (lam i) (xor (det.toFun (g.val i j hij)) (lam j)) = false
      exact bool_xor_eq_3_rev _ _ _ (hlam i j hij)

private lemma part1b :
    ¬ IsCech1Coboundary s1Cover (fun i j hij => mobiusCocycle.val i j hij) := by
  rintro ⟨lam, hlam⟩
  have h01 := hlam ⟨0, by decide⟩ ⟨1, by decide⟩ trivial
  have h12 := hlam ⟨1, by decide⟩ ⟨2, by decide⟩ trivial
  have h02 := hlam ⟨0, by decide⟩ ⟨2, by decide⟩ trivial
  dsimp only [mobiusCocycle] at h01 h12 h02
  cases lam ⟨0, by decide⟩ <;> cases lam ⟨1, by decide⟩ <;> cases lam ⟨2, by decide⟩ <;>
    simp_all

/-! ## Part 2: Stage 2 (Spin obstruction in H^2) -/

private lemma ext_diff_iota {H E : Grp} (ext : CentralExt H E) {e₁ e₂ : E.Carrier}
    (h : ext.pi.toFun e₁ = ext.pi.toFun e₂) :
    ∃ z : Bool, e₁ = E.mul (ext.iota.toFun z) e₂ := by
  have hpi : ext.pi.toFun (E.mul e₁ (E.inv e₂)) = H.one := by
    rw [ext.pi.map_mul, grp_hom_map_inv, h, grp_mul_inv_cancel]
  rcases (ext.exact (E.mul e₁ (E.inv e₂))).mp hpi with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  apply grp_mul_right_cancel E (c := E.inv e₂)
  rw [E.mul_assoc, grp_mul_inv_cancel, grp_mul_one, hz]

private lemma iota_false {H E : Grp} (ext : CentralExt H E) : ext.iota.toFun false = E.one :=
  grp_hom_map_one ext.iota

private lemma ext_central_bool {H E : Grp} (ext : CentralExt H E) (z : Bool) (e : E.Carrier) :
    E.mul (ext.iota.toFun z) e = E.mul e (ext.iota.toFun z) :=
  ext.central z e

private lemma iota_xor {H E : Grp} (ext : CentralExt H E) (a b : Bool) :
    ext.iota.toFun (xor a b) = E.mul (ext.iota.toFun a) (ext.iota.toFun b) :=
  ext.iota.map_mul a b

private lemma part2_cocycle {H E : Grp} (ext : CentralExt H E) (U : Cover)
    (g : CechCocycle U H) (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U)
    (hob : IsLiftObstruction ext U g gtilde c) :
    IsCech2Cocycle U c := by
  intro i j k l h4
  have h_jkl := (U.ov4_sub i j k l h4).1
  have h_ikl := (U.ov4_sub i j k l h4).2.1
  have h_ijl := (U.ov4_sub i j k l h4).2.2.1
  have h_ijk := (U.ov4_sub i j k l h4).2.2.2
  have eq1 : E.mul (E.mul (gtilde i j (U.ov3_sub i j k h_ijk).1)
                          (gtilde j k (U.ov3_sub i j k h_ijk).2.1))
                   (gtilde k l (U.ov3_sub i k l h_ikl).2.1) =
             E.mul (ext.iota.toFun (xor (c i j k h_ijk) (c i k l h_ikl)))
                   (gtilde i l (U.ov3_sub i k l h_ikl).2.2) := by
    rw [hob.2 i j k h_ijk, E.mul_assoc, hob.2 i k l h_ikl, ← E.mul_assoc, ← iota_xor]
  have eq2 : E.mul (gtilde i j (U.ov3_sub i j l h_ijl).1)
                   (E.mul (gtilde j k (U.ov3_sub j k l h_jkl).1)
                          (gtilde k l (U.ov3_sub j k l h_jkl).2.1)) =
             E.mul (ext.iota.toFun (xor (c j k l h_jkl) (c i j l h_ijl)))
                   (gtilde i l (U.ov3_sub i j l h_ijl).2.2) := by
    rw [hob.2 j k l h_jkl, ← E.mul_assoc, ← ext_central_bool, E.mul_assoc, hob.2 i j l h_ijl,
        ← E.mul_assoc, ← iota_xor]
  have eq3 : E.mul (ext.iota.toFun (xor (c i j k h_ijk) (c i k l h_ikl)))
                   (gtilde i l (U.ov3_sub i k l h_ikl).2.2) =
             E.mul (ext.iota.toFun (xor (c j k l h_jkl) (c i j l h_ijl)))
                   (gtilde i l (U.ov3_sub i j l h_ijl).2.2) := by
    rw [← eq1, ← eq2, E.mul_assoc]
  have eq4 : xor (c i j k h_ijk) (c i k l h_ikl) = xor (c j k l h_jkl) (c i j l h_ijl) :=
    ext.iota_inj _ _ (grp_mul_right_cancel E eq3)
  exact bool_xor_cocycle _ _ _ _ eq4

private lemma part2_indep {H E : Grp} (ext : CentralExt H E) (U : Cover)
    (g : CechCocycle U H) (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U)
    (hob : IsLiftObstruction ext U g gtilde c)
    (gtilde' : ∀ i j, U.ov2 i j → E.Carrier) (c' : Cech2Cochain U)
    (hob' : IsLiftObstruction ext U g gtilde' c') :
    Cech2Cohomologous U c c' := by
  have hdiff : ∀ i j (hij : U.ov2 i j),
      ∃ z : Bool, gtilde' i j hij = E.mul (ext.iota.toFun z) (gtilde i j hij) := by
    intro i j hij
    exact ext_diff_iota ext ((hob'.1 i j hij).trans (hob.1 i j hij).symm)
  let β : Cech1Cochain U := fun i j hij => Classical.choose (hdiff i j hij)
  have hβ : ∀ i j (hij : U.ov2 i j),
      gtilde' i j hij = E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij) :=
    fun i j hij => Classical.choose_spec (hdiff i j hij)
  refine ⟨β, fun i j k h3 => ?_⟩
  have h1 := hob'.2 i j k h3
  rw [hβ i j _, hβ j k _, hβ i k _] at h1
  have lhs_eq : E.mul (E.mul (ext.iota.toFun (β i j (U.ov3_sub i j k h3).1))
                             (gtilde i j (U.ov3_sub i j k h3).1))
                      (E.mul (ext.iota.toFun (β j k (U.ov3_sub i j k h3).2.1))
                             (gtilde j k (U.ov3_sub i j k h3).2.1)) =
                E.mul (ext.iota.toFun (xor (xor (β i j (U.ov3_sub i j k h3).1)
                                                (β j k (U.ov3_sub i j k h3).2.1))
                                           (c i j k h3)))
                      (gtilde i k (U.ov3_sub i j k h3).2.2) := by
    rw [E.mul_assoc, ← E.mul_assoc (gtilde i j _), ← ext_central_bool,
        E.mul_assoc (ext.iota.toFun (β j k (U.ov3_sub i j k h3).2.1)), hob.2 i j k h3,
        ← E.mul_assoc, ← E.mul_assoc, ← iota_xor, ← iota_xor]
  have rhs_eq : E.mul (ext.iota.toFun (c' i j k h3))
                      (E.mul (ext.iota.toFun (β i k (U.ov3_sub i j k h3).2.2))
                             (gtilde i k (U.ov3_sub i j k h3).2.2)) =
                E.mul (ext.iota.toFun (xor (c' i j k h3) (β i k (U.ov3_sub i j k h3).2.2)))
                      (gtilde i k (U.ov3_sub i j k h3).2.2) := by
    rw [← E.mul_assoc, ← iota_xor]
  rw [lhs_eq, rhs_eq] at h1
  have h2 := ext.iota_inj _ _ (grp_mul_right_cancel E h1)
  exact bool_xor_eq_5 _ _ _ _ _ h2

private lemma part2_gauge {H E : Grp} (ext : CentralExt H E) (U : Cover)
    (g : CechCocycle U H) (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U)
    (hob : IsLiftObstruction ext U g gtilde c)
    (g' : CechCocycle U H) (gtilde' : ∀ i j, U.ov2 i j → E.Carrier) (c' : Cech2Cochain U)
    (hgauge : GaugeEquiv U H g g') (hob' : IsLiftObstruction ext U g' gtilde' c') :
    Cech2Cohomologous U c c' := by
  rcases hgauge with ⟨h, hh⟩
  let htilde : U.Idx → E.Carrier := fun i => Classical.choose (ext.pi_surj (h i))
  have hhtilde : ∀ i, ext.pi.toFun (htilde i) = h i :=
    fun i => Classical.choose_spec (ext.pi_surj (h i))
  let gtilde'' : ∀ i j, U.ov2 i j → E.Carrier :=
    fun i j hij => E.mul (htilde i) (E.mul (gtilde i j hij) (E.inv (htilde j)))
  have hob'' : IsLiftObstruction ext U g' gtilde'' c := by
    constructor
    · intro i j hij
      dsimp only [gtilde'']
      rw [ext.pi.map_mul, ext.pi.map_mul, grp_hom_map_inv, hhtilde i, hhtilde j,
          hob.1 i j hij, hh i j hij]
    · intro i j k h3
      dsimp only [gtilde'']
      rw [E.mul_assoc (htilde i), E.mul_assoc (gtilde i j _), ← E.mul_assoc (E.inv (htilde j)),
          E.inv_mul_cancel, E.one_mul, ← E.mul_assoc (gtilde i j _), hob.2 i j k h3,
          E.mul_assoc, ← E.mul_assoc (htilde i), ← ext_central_bool, E.mul_assoc]
  exact part2_indep ext U g' gtilde'' c hob'' gtilde' c' hob'

private lemma part2_lift_iff {H E : Grp} (ext : CentralExt H E) (U : Cover)
    (g : CechCocycle U H) (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U)
    (hob : IsLiftObstruction ext U g gtilde c) :
    (∃ ghat : CechCocycle U E, ∀ i j hij, ext.pi.toFun (ghat.val i j hij) = g.val i j hij) ↔
      IsCech2Coboundary U c := by
  constructor
  · rintro ⟨ghat, hghat⟩
    have hob0 : IsLiftObstruction ext U g ghat.val (fun _ _ _ _ => false) := by
      refine ⟨hghat, fun i j k h3 => ?_⟩
      change E.mul _ _ = E.mul (ext.iota.toFun false) _
      rw [iota_false, E.one_mul, ghat.cocycle i j k h3]
    rcases part2_indep ext U g gtilde c hob ghat.val _ hob0 with ⟨β, hβ⟩
    refine ⟨β, fun i j k h3 => ?_⟩
    have h := hβ i j k h3
    simp only [Bool.xor_false] at h
    exact h
  · rintro ⟨β, hβ⟩
    let ghat : CechCocycle U E :=
      { val := fun i j hij => E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij)
        cocycle := fun i j k h3 => by
          rw [E.mul_assoc, ← E.mul_assoc (gtilde i j _), ← ext_central_bool,
              E.mul_assoc (ext.iota.toFun (β j k (U.ov3_sub i j k h3).2.1)), hob.2 i j k h3,
              ← E.mul_assoc, ← E.mul_assoc, ← iota_xor, ← iota_xor]
          have hbool : xor (xor (β i j (U.ov3_sub i j k h3).1) (β j k (U.ov3_sub i j k h3).2.1))
                           (c i j k h3) = β i k (U.ov3_sub i j k h3).2.2 :=
            bool_xor_eq_4 _ _ _ _ (hβ i j k h3)
          change E.mul (ext.iota.toFun (xor (xor (β i j (U.ov3_sub i j k h3).1)
                                                 (β j k (U.ov3_sub i j k h3).2.1))
                                            (c i j k h3)))
                       (gtilde i k (U.ov3_sub i j k h3).2.2) =
                 E.mul (ext.iota.toFun (β i k (U.ov3_sub i j k h3).2.2))
                       (gtilde i k (U.ov3_sub i j k h3).2.2)
          rw [hbool] }
    refine ⟨ghat, fun i j hij => ?_⟩
    change ext.pi.toFun (E.mul (ext.iota.toFun (β i j hij)) (gtilde i j hij)) = g.val i j hij
    rw [ext.pi.map_mul, (ext.exact _).mpr ⟨β i j hij, rfl⟩, H.one_mul, hob.1 i j hij]

private lemma part2 :
    ∀ (H E : Grp) (ext : CentralExt H E) (U : Cover) (g : CechCocycle U H)
      (gtilde : ∀ i j, U.ov2 i j → E.Carrier) (c : Cech2Cochain U),
      IsLiftObstruction ext U g gtilde c →
        IsCech2Cocycle U c ∧
        (∀ gtilde' c', IsLiftObstruction ext U g gtilde' c' → Cech2Cohomologous U c c') ∧
        (∀ g' gtilde' c', GaugeEquiv U H g g' → IsLiftObstruction ext U g' gtilde' c' →
          Cech2Cohomologous U c c') ∧
        ((∃ ghat : CechCocycle U E, ∀ i j hij, ext.pi.toFun (ghat.val i j hij) = g.val i j hij) ↔
          IsCech2Coboundary U c) ∧
        (∀ (V : Cover) (φ : CoverMap V U),
          IsLiftObstruction ext V (pullbackCocycle φ g)
            (fun i j hij => gtilde (φ.map i) (φ.map j) (φ.map_ov2 i j hij))
            (fun i j k h => c (φ.map i) (φ.map j) (φ.map k) (φ.map_ov3 i j k h))) := by
  intro H E ext U g gtilde c hob
  refine ⟨part2_cocycle ext U g gtilde c hob,
          fun gtilde' c' hob' => part2_indep ext U g gtilde c hob gtilde' c' hob',
          fun g' gtilde' c' hgauge hob' => part2_gauge ext U g gtilde c hob g' gtilde' c' hgauge hob',
          part2_lift_iff ext U g gtilde c hob,
          fun V φ => ⟨fun i j hij => hob.1 (φ.map i) (φ.map j) (φ.map_ov2 i j hij),
                      fun i j k h => hob.2 (φ.map i) (φ.map j) (φ.map k) (φ.map_ov3 i j k h)⟩⟩

/-! ## Part 3: Universal Schreier class in H^2_grp(H; Z_2) -/

private lemma part3_cocycle {H E : Grp} (ext : CentralExt H E)
    (s : H.Carrier → E.Carrier) (ω : H.Carrier → H.Carrier → Bool)
    (hs : IsSchreierCocycle ext s ω) :
    IsGrp2Cocycle H ω := by
  intro x y z
  have eq1 : E.mul (E.mul (s x) (s y)) (s z) =
      E.mul (ext.iota.toFun (xor (ω x y) (ω (H.mul x y) z))) (s (H.mul (H.mul x y) z)) := by
    rw [hs.2 x y, E.mul_assoc, hs.2 (H.mul x y) z, ← E.mul_assoc, ← iota_xor]
  have eq2 : E.mul (s x) (E.mul (s y) (s z)) =
      E.mul (ext.iota.toFun (xor (ω y z) (ω x (H.mul y z)))) (s (H.mul x (H.mul y z))) := by
    rw [hs.2 y z, ← E.mul_assoc, ← ext_central_bool, E.mul_assoc, hs.2 x (H.mul y z),
        ← E.mul_assoc, ← iota_xor]
  have eq3 : E.mul (ext.iota.toFun (xor (ω x y) (ω (H.mul x y) z))) (s (H.mul (H.mul x y) z)) =
      E.mul (ext.iota.toFun (xor (ω y z) (ω x (H.mul y z)))) (s (H.mul (H.mul x y) z)) := by
    rw [← eq1, E.mul_assoc, eq2, H.mul_assoc]
  have eq4 := ext.iota_inj _ _ (grp_mul_right_cancel E eq3)
  exact bool_xor_cocycle _ _ _ _ eq4

private lemma part3_indep {H E : Grp} (ext : CentralExt H E)
    (s : H.Carrier → E.Carrier) (ω : H.Carrier → H.Carrier → Bool)
    (hs : IsSchreierCocycle ext s ω)
    (s' : H.Carrier → E.Carrier) (ω' : H.Carrier → H.Carrier → Bool)
    (hs' : IsSchreierCocycle ext s' ω') :
    Grp2Cohomologous H ω ω' := by
  have hdiff : ∀ x, ∃ z : Bool, s' x = E.mul (ext.iota.toFun z) (s x) :=
    fun x => ext_diff_iota ext ((hs'.1 x).trans (hs.1 x).symm)
  let η : H.Carrier → Bool := fun x => Classical.choose (hdiff x)
  have hη : ∀ x, s' x = E.mul (ext.iota.toFun (η x)) (s x) :=
    fun x => Classical.choose_spec (hdiff x)
  refine ⟨η, fun x y => ?_⟩
  have h1 := hs'.2 x y
  rw [hη x, hη y, hη (H.mul x y)] at h1
  have lhs_eq : E.mul (E.mul (ext.iota.toFun (η x)) (s x)) (E.mul (ext.iota.toFun (η y)) (s y)) =
      E.mul (ext.iota.toFun (xor (xor (η x) (η y)) (ω x y))) (s (H.mul x y)) := by
    rw [E.mul_assoc (ext.iota.toFun (η x)), ← E.mul_assoc (s x), ← ext_central_bool,
        E.mul_assoc (ext.iota.toFun (η y)), hs.2 x y,
        ← E.mul_assoc (ext.iota.toFun (η y)), ← E.mul_assoc (ext.iota.toFun (η x)),
        ← E.mul_assoc (ext.iota.toFun (η x)), ← iota_xor, ← iota_xor]
  have rhs_eq : E.mul (ext.iota.toFun (ω' x y)) (E.mul (ext.iota.toFun (η (H.mul x y))) (s (H.mul x y))) =
      E.mul (ext.iota.toFun (xor (ω' x y) (η (H.mul x y)))) (s (H.mul x y)) := by
    rw [← E.mul_assoc, ← iota_xor]
  rw [lhs_eq, rhs_eq] at h1
  have h2 := ext.iota_inj _ _ (grp_mul_right_cancel E h1)
  exact bool_xor_eq_5 _ _ _ _ _ h2

private lemma part3_split_iff {H E : Grp} (ext : CentralExt H E)
    (s : H.Carrier → E.Carrier) (ω : H.Carrier → H.Carrier → Bool)
    (hs : IsSchreierCocycle ext s ω) :
    (∃ σ : GrpHom H E, ∀ x, ext.pi.toFun (σ.toFun x) = x) ↔ IsGrp2Coboundary H ω := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hs0 : IsSchreierCocycle ext σ.toFun (fun _ _ => false) := by
      refine ⟨hσ, fun x y => ?_⟩
      change E.mul _ _ = E.mul (ext.iota.toFun false) _
      rw [iota_false, E.one_mul, σ.map_mul]
    rcases part3_indep ext s ω hs σ.toFun _ hs0 with ⟨η, hη⟩
    refine ⟨η, fun x y => ?_⟩
    have h := hη x y
    simp only [Bool.xor_false] at h
    exact h
  · rintro ⟨η, hη⟩
    let σ : GrpHom H E :=
      { toFun := fun x => E.mul (ext.iota.toFun (η x)) (s x)
        map_mul := fun x y => by
          symm
          rw [E.mul_assoc (ext.iota.toFun (η x)), ← E.mul_assoc (s x), ← ext_central_bool,
              E.mul_assoc (ext.iota.toFun (η y)), hs.2 x y,
              ← E.mul_assoc (ext.iota.toFun (η y)), ← E.mul_assoc (ext.iota.toFun (η x)),
              ← E.mul_assoc (ext.iota.toFun (η x)), ← iota_xor, ← iota_xor]
          have hbool : xor (xor (η x) (η y)) (ω x y) = η (H.mul x y) :=
            bool_xor_eq_4 _ _ _ _ (hη x y)
          change E.mul (ext.iota.toFun (xor (xor (η x) (η y)) (ω x y))) (s (H.mul x y)) =
                 E.mul (ext.iota.toFun (η (H.mul x y))) (s (H.mul x y))
          rw [hbool] }
    refine ⟨σ, fun x => ?_⟩
    change ext.pi.toFun (E.mul (ext.iota.toFun (η x)) (s x)) = x
    rw [ext.pi.map_mul, (ext.exact _).mpr ⟨η x, rfl⟩, H.one_mul, hs.1 x]

private lemma part3 :
    ∀ (H E : Grp) (ext : CentralExt H E) (s : H.Carrier → E.Carrier)
      (ω : H.Carrier → H.Carrier → Bool),
      IsSchreierCocycle ext s ω →
        IsGrp2Cocycle H ω ∧
        (∀ s' ω', IsSchreierCocycle ext s' ω' → Grp2Cohomologous H ω ω') ∧
        ((∃ σ : GrpHom H E, ∀ x, ext.pi.toFun (σ.toFun x) = x) ↔ IsGrp2Coboundary H ω) ∧
        (∀ (U : Cover) (g : CechCocycle U H),
          IsLiftObstruction ext U g
            (fun i j hij => s (g.val i j hij))
            (fun i j k h => ω (g.val i j (U.ov3_sub i j k h).1)
                              (g.val j k (U.ov3_sub i j k h).2.1))) := by
  intro H E ext s ω hs
  refine ⟨part3_cocycle ext s ω hs,
          fun s' ω' hs' => part3_indep ext s ω hs s' ω' hs',
          part3_split_iff ext s ω hs,
          fun U g => ⟨fun i j hij => hs.1 (g.val i j hij),
                      fun i j k h => by rw [hs.2, g.cocycle i j k h]⟩⟩

/-! ## Part 4: Identification with w_2 via 1 -> Z_2 -> Q_8 -> V_4 -> SO(3) -/

private def q8Pi : Q8 → Bool × Bool
  | .p1 => (false, false)
  | .m1 => (false, false)
  | .pi => (true, false)
  | .mi => (true, false)
  | .pj => (false, true)
  | .mj => (false, true)
  | .pk => (true, true)
  | .mk => (true, true)

private def q8Sec : Bool × Bool → Q8
  | (false, false) => .p1
  | (true, false) => .pi
  | (false, true) => .pj
  | (true, true) => .pk

private def q8Ext : CentralExt V4Grp Q8Grp where
  iota :=
    { toFun := fun b => match b with | true => .m1 | false => .p1
      map_mul := fun a b => by cases a <;> cases b <;> rfl }
  pi :=
    { toFun := q8Pi
      map_mul := fun a b => by cases a <;> cases b <;> rfl }
  iota_inj := fun a b h => by cases a <;> cases b <;> first | rfl | exact nomatch h
  pi_surj := fun ⟨a, b⟩ => ⟨q8Sec (a, b), by cases a <;> cases b <;> rfl⟩
  exact := fun e => by
    cases e
    · exact ⟨fun _ => ⟨false, rfl⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨true, rfl⟩, fun _ => rfl⟩
    · exact ⟨(fun h => nomatch h), (fun ⟨z, hz⟩ => by cases z <;> exact nomatch hz)⟩
    · exact ⟨(fun h => nomatch h), (fun ⟨z, hz⟩ => by cases z <;> exact nomatch hz)⟩
    · exact ⟨(fun h => nomatch h), (fun ⟨z, hz⟩ => by cases z <;> exact nomatch hz)⟩
    · exact ⟨(fun h => nomatch h), (fun ⟨z, hz⟩ => by cases z <;> exact nomatch hz)⟩
    · exact ⟨(fun h => nomatch h), (fun ⟨z, hz⟩ => by cases z <;> exact nomatch hz)⟩
    · exact ⟨(fun h => nomatch h), (fun ⟨z, hz⟩ => by cases z <;> exact nomatch hz)⟩
  central := fun z e => by cases z <;> cases e <;> rfl

private lemma q8Sec_schreier : IsSchreierCocycle q8Ext q8Sec w2Gamma3 := by
  constructor
  · rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl

private lemma part4 :
    ∃ ext : CentralExt V4Grp Q8Grp,
      (∀ q : Q8, ∀ a : Fin 3,
        Q8.mul (Q8.mul q (q8Basis a)) (Q8.inv q) =
          if v4DiagSO3 (ext.pi.toFun q) a = 1 then q8Basis a else Q8.mul Q8.m1 (q8Basis a)) ∧
      (∀ u : Bool × Bool, v4DiagSO3 u 0 * v4DiagSO3 u 1 * v4DiagSO3 u 2 = 1) ∧
      (∀ u : Bool × Bool, xor (xor (projX u) (projY u)) (projXY u) = false) ∧
      (∀ s ω, IsSchreierCocycle ext s ω → Grp2Cohomologous V4Grp ω w2Gamma3) ∧
      (¬ IsGrp2Coboundary V4Grp w2Gamma3) ∧
      (∀ c_xx c_xy c_yy : Bool, IsS3InvQuad c_xx c_xy c_yy →
        (c_xx = false ∧ c_xy = false ∧ c_yy = false) ∨
        (c_xx = true ∧ c_xy = true ∧ c_yy = true)) := by
  refine ⟨q8Ext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q a
    rcases a with ⟨av, alt⟩
    match av with
    | 0 | 1 | 2 => cases q <;> rfl
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · intro s ω hs
    exact part3_indep q8Ext s ω hs q8Sec w2Gamma3 q8Sec_schreier
  · rintro ⟨η, hη⟩
    have h0 := hη (false, false) (false, false)
    have h1 := hη (true, false) (true, false)
    dsimp only [w2Gamma3, grpCup, projX, projY, projXY, grpDelta1, V4Grp] at h0 h1
    cases η (false, false) <;> cases η (true, false) <;> simp_all
  · intro c_xx c_xy c_yy h
    unfold IsS3InvQuad at h
    cases c_xx <;> cases c_xy <;> cases c_yy <;> simp_all

end OMA.S_mo_275514

theorem OMA.solution : type_of% @OMA.S_mo_275514.main :=
  ⟨OMA.S_mo_275514.part1a, OMA.S_mo_275514.part1b, OMA.S_mo_275514.part2,
   OMA.S_mo_275514.part3, OMA.S_mo_275514.part4⟩
