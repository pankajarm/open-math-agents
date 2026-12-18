import OMAStatements.S_mo_498652

open OMA.S_mo_498652

/-! ### Helper iso combinators -/

private def qIsoSymm {C : QLinCat} {X Y : C.Obj} (e : QIso C X Y) : QIso C Y X where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

private def qIsoTrans {C : QLinCat} {X Y Z : C.Obj} (e1 : QIso C X Y) (e2 : QIso C Y Z) :
    QIso C X Z where
  toFun := C.comp e2.toFun e1.toFun
  invFun := C.comp e1.invFun e2.invFun
  left_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e2.invFun, e2.left_inv, C.id_comp, e1.left_inv]
  right_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e1.toFun, e1.right_inv, C.id_comp, e2.right_inv]

private def qIsoMap {C D : QLinCat} (F : QLinFunctor C D) {X Y : C.Obj} (e : QIso C X Y) :
    QIso D (F.obj X) (F.obj Y) where
  toFun := F.map e.toFun
  invFun := F.map e.invFun
  left_inv := by rw [← F.map_comp, e.left_inv, F.map_id]
  right_inv := by rw [← F.map_comp, e.right_inv, F.map_id]

private lemma rat_nat_ne_zero {d : Nat} (hd : 1 ≤ d) : (d : ℚ) ≠ 0 := by
  intro h
  have h1 : (d : ℚ) = ((0 : Nat) : ℚ) := by simpa using h
  have h2 : d = 0 := by exact_mod_cast h1
  omega

/-! ### Part 1: Trace-unit direct summand splitting -/

private lemma part1 (Ck CL : QLinCat) (d : Nat) (T : TracePair Ck CL d) (hd : 1 ≤ d)
    (M : Ck.Obj) :
    IsDirectSummand Ck M (T.res.obj (T.bc.obj M)) ∧
    ∃ (e : Ck.Hom (T.res.obj (T.bc.obj M)) (T.res.obj (T.bc.obj M)))
      (s : Ck.Hom M (T.res.obj (T.bc.obj M)))
      (r : Ck.Hom (T.res.obj (T.bc.obj M)) M),
      Ck.comp e e = e ∧ Ck.comp r s = Ck.id M ∧ Ck.comp s r = e := by
  let s := T.unit M
  let r := Ck.smul (d : ℚ)⁻¹ (T.trace M)
  let e := Ck.comp s r
  have hrs : Ck.comp r s = Ck.id M := by
    dsimp only [r, s]
    rw [Ck.comp_smul_left, T.trace_comp_unit, Ck.smul_mul]
    have hinv : (d : ℚ)⁻¹ * (d : ℚ) = 1 := by
      rw [mul_comm, Rat.mul_inv_cancel _ (rat_nat_ne_zero hd)]
    rw [hinv, Ck.smul_one]
  have hee : Ck.comp e e = e := by
    dsimp only [e]
    rw [Ck.comp_assoc, ← Ck.comp_assoc r s r, hrs, Ck.id_comp]
  exact ⟨⟨s, r, hrs⟩, e, s, r, hee, hrs, rfl⟩

/-! ### Part 2: Fully faithful functors reflect isomorphisms & lift idempotents -/

private lemma part2 (C D : QLinCat) (F : QLinFunctor C D) (hF : IsFullyFaithful F) :
    (∀ (X Y : C.Obj), Nonempty (QIso D (F.obj X) (F.obj Y)) → Nonempty (QIso C X Y)) ∧
    (∀ (X : C.Obj) (e : D.Hom (F.obj X) (F.obj X)),
      D.comp e e = e →
      ∃ eC : C.Hom X X,
        F.map eC = e ∧ C.comp eC eC = eC ∧
        ∀ eC' : C.Hom X X, F.map eC' = e → eC' = eC) := by
  refine ⟨?_, ?_⟩
  · rintro X Y ⟨iso⟩
    rcases hF.1 iso.toFun with ⟨f, hf⟩
    rcases hF.1 iso.invFun with ⟨g, hg⟩
    refine ⟨⟨f, g, ?_, ?_⟩⟩
    · apply hF.2
      rw [F.map_comp, F.map_id, hg, hf, iso.left_inv]
    · apply hF.2
      rw [F.map_comp, F.map_id, hf, hg, iso.right_inv]
  · intro X e hee
    rcases hF.1 e with ⟨eC, heC⟩
    refine ⟨eC, heC, ?_, fun eC' heC' => hF.2 eC' eC (heC'.trans heC.symm)⟩
    apply hF.2
    rw [F.map_comp, heC, hee]

/-! ### Part 3: Motive descent for abelian varieties -/

private lemma part3 (AVk AVL Motk MotL : QLinCat) (d : Nat)
    (h1k : QLinFunctor AVk Motk) (h1L : QLinFunctor AVL MotL)
    (T : TracePair Motk MotL d)
    (bcAV : QLinFunctor AVk AVL) (resAV : QLinFunctor AVL AVk)
    (hd : 1 ≤ d)
    (hKar : IsIdempotentComplete AVk)
    (hFFk : IsFullyFaithful h1k)
    (hFFL : IsFullyFaithful h1L)
    (hbc_compat : ∀ X : AVk.Obj, Nonempty (QIso MotL (h1L.obj (bcAV.obj X)) (T.bc.obj (h1k.obj X))))
    (hres_compat : ∀ A : AVL.Obj, Nonempty (QIso Motk (h1k.obj (resAV.obj A)) (T.res.obj (h1L.obj A))))
    (M : Motk.Obj) (A : AVL.Obj)
    (hMA : Nonempty (QIso MotL (T.bc.obj M) (h1L.obj A))) :
    IsDirectSummand Motk M (h1k.obj (resAV.obj A)) ∧
    ∃ A0 : AVk.Obj,
      Nonempty (QIso Motk (h1k.obj A0) M) ∧
      Nonempty (QIso AVL (bcAV.obj A0) A) := by
  rcases hMA with ⟨isoMA⟩
  rcases hres_compat A with ⟨isoRes⟩
  -- `T.res (T.bc M) ≅ T.res (h1L A) ≅ h1k (resAV A)`
  let isoN : QIso Motk (T.res.obj (T.bc.obj M)) (h1k.obj (resAV.obj A)) :=
    qIsoTrans (qIsoMap T.res isoMA) (qIsoSymm isoRes)
  rcases (part1 Motk MotL d T hd M).2 with ⟨_, s, r, _, hrs, _⟩
  let s' : Motk.Hom M (h1k.obj (resAV.obj A)) := Motk.comp isoN.toFun s
  let r' : Motk.Hom (h1k.obj (resAV.obj A)) M := Motk.comp r isoN.invFun
  have hr's' : Motk.comp r' s' = Motk.id M := by
    dsimp only [r', s']
    rw [Motk.comp_assoc, ← Motk.comp_assoc isoN.invFun isoN.toFun s, isoN.left_inv,
        Motk.id_comp, hrs]
  let eMot : Motk.Hom (h1k.obj (resAV.obj A)) (h1k.obj (resAV.obj A)) := Motk.comp s' r'
  have heMot : Motk.comp eMot eMot = eMot := by
    dsimp only [eMot]
    rw [Motk.comp_assoc, ← Motk.comp_assoc r' s' r', hr's', Motk.id_comp]
  rcases (part2 AVk Motk h1k hFFk).2 (resAV.obj A) eMot heMot with ⟨eAV, heAV_map, heAV_idem, _⟩
  rcases hKar eAV heAV_idem with ⟨A0, sAV, rAV, hrAVsAV, hsAVrAV⟩
  let isoA0M : QIso Motk (h1k.obj A0) M := {
    toFun := Motk.comp r' (h1k.map sAV)
    invFun := Motk.comp (h1k.map rAV) s'
    left_inv := by
      rw [Motk.comp_assoc, ← Motk.comp_assoc s' r' (h1k.map sAV)]
      change Motk.comp (h1k.map rAV) (Motk.comp eMot (h1k.map sAV)) = Motk.id (h1k.obj A0)
      rw [← heAV_map, ← h1k.map_comp, ← h1k.map_comp, ← hsAVrAV,
          AVk.comp_assoc, ← AVk.comp_assoc rAV sAV, hrAVsAV, AVk.id_comp, h1k.map_id]
    right_inv := by
      rw [Motk.comp_assoc, ← Motk.comp_assoc (h1k.map sAV) (h1k.map rAV) s', ← h1k.map_comp,
          hsAVrAV, heAV_map]
      change Motk.comp r' (Motk.comp (Motk.comp s' r') s') = Motk.id M
      rw [← Motk.comp_assoc r' (Motk.comp s' r') s', ← Motk.comp_assoc r' s' r',
          hr's', Motk.id_comp, hr's']
  }
  rcases hbc_compat A0 with ⟨isoBC0⟩
  let isoLA0 : QIso MotL (h1L.obj (bcAV.obj A0)) (h1L.obj A) :=
    qIsoTrans isoBC0 (qIsoTrans (qIsoMap T.bc isoA0M) isoMA)
  have hisoAV : Nonempty (QIso AVL (bcAV.obj A0) A) :=
    (part2 AVL MotL h1L hFFL).1 (bcAV.obj A0) A ⟨isoLA0⟩
  exact ⟨⟨s', r', hr's'⟩, A0, ⟨isoA0M⟩, hisoAV⟩

/-! ### Part 4: Concrete `ℚ`-linear trace-splitting on `Fin d → ℚ` -/

private lemma ratSum_go_const (d : Nat) (v : ℚ) :
    ∀ (k : Nat) (hk : k ≤ d), ratSum.go d (diagVec d v) k hk = (k : ℚ) * v
  | 0, _ => by simp [ratSum.go]
  | k + 1, hk => by
    simp only [ratSum.go, ratSum_go_const d v k (Nat.le_of_succ_le hk), diagVec,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private lemma part4 (d : Nat) (hd : 1 ≤ d) :
    (∀ v : ℚ, avgTrace d (diagVec d v) = v) ∧
    (∀ f : Fin d → ℚ, diagVec d (avgTrace d (diagVec d (avgTrace d f))) = diagVec d (avgTrace d f)) := by
  have havg : ∀ v : ℚ, avgTrace d (diagVec d v) = v := fun v => by
    dsimp only [avgTrace, ratSum]
    rw [ratSum_go_const d v d (Nat.le_refl d), ← mul_assoc,
        mul_comm (d : ℚ)⁻¹ (d : ℚ), Rat.mul_inv_cancel _ (rat_nat_ne_zero hd), one_mul]
  exact ⟨havg, fun f => by rw [havg]⟩

theorem OMA.solution : type_of% @OMA.S_mo_498652.main :=
  ⟨part1, part2, part3, part4⟩
