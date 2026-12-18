import OMAStatements.S_mo_313189

namespace OMA.S_mo_313189

/-! ### Basic AbGrp & AddCat Helpers -/

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_neg_cancel (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.neg_add_cancel G.zero
  rwa [ab_add_zero] at h

private theorem ab_neg_add (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h : G.add (G.add (G.neg a) (G.neg b)) (G.add a b) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
        G.add_assoc a (G.neg b) b, G.neg_add_cancel, ab_add_zero, G.neg_add_cancel]
  have h2 : G.add (G.add (G.neg a) (G.neg b)) (G.add (G.add a b) (G.neg (G.add a b))) =
      G.add (G.add (G.neg a) (G.neg b)) G.zero := by
    rw [ab_add_neg_cancel]
  rw [← G.add_assoc, h, G.zero_add, ab_add_zero] at h2
  exact h2

private theorem ab_sub_eq_zero (G : AbGrp) {a b : G.Carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h2 := congrArg (fun z => G.add z b) h
  rw [G.add_assoc, G.neg_add_cancel, ab_add_zero, G.zero_add] at h2
  exact h2

private theorem abHom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h
  rw [← B.add_assoc, B.neg_add_cancel, B.zero_add] at h2
  exact h2.symm

private theorem abHom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.neg_add_cancel, abHom_map_zero]
  have h2 := congrArg (fun z => B.add z (B.neg (f.toFun x))) h
  rw [B.add_assoc, ab_add_neg_cancel, ab_add_zero, B.zero_add] at h2
  exact h2

private theorem addCat_comp_zero_left (C : AddCat) {X Y Z : C.Obj} (f : (C.Hom X Y).Carrier) :
    C.comp (C.Hom Y Z).zero f = (C.Hom X Z).zero := by
  have h := C.comp_add_left (C.Hom Y Z).zero (C.Hom Y Z).zero f
  rw [(C.Hom Y Z).zero_add] at h
  have h2 := congrArg ((C.Hom X Z).add ((C.Hom X Z).neg (C.comp (C.Hom Y Z).zero f))) h
  rw [← (C.Hom X Z).add_assoc, (C.Hom X Z).neg_add_cancel, (C.Hom X Z).zero_add] at h2
  exact h2.symm

private theorem addCat_comp_zero_right (C : AddCat) {X Y Z : C.Obj} (g : (C.Hom Y Z).Carrier) :
    C.comp g (C.Hom X Y).zero = (C.Hom X Z).zero := by
  have h := C.comp_add_right g (C.Hom X Y).zero (C.Hom X Y).zero
  rw [(C.Hom X Y).zero_add] at h
  have h2 := congrArg ((C.Hom X Z).add ((C.Hom X Z).neg (C.comp g (C.Hom X Y).zero))) h
  rw [← (C.Hom X Z).add_assoc, (C.Hom X Z).neg_add_cancel, (C.Hom X Z).zero_add] at h2
  exact h2.symm

private theorem addCat_comp_neg_left (C : AddCat) {X Y Z : C.Obj}
    (g : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier) :
    C.comp ((C.Hom Y Z).neg g) f = (C.Hom X Z).neg (C.comp g f) := by
  have h : (C.Hom X Z).add (C.comp ((C.Hom Y Z).neg g) f) (C.comp g f) = (C.Hom X Z).zero := by
    rw [← C.comp_add_left, (C.Hom Y Z).neg_add_cancel, addCat_comp_zero_left]
  have h2 := congrArg (fun z => (C.Hom X Z).add z ((C.Hom X Z).neg (C.comp g f))) h
  rw [(C.Hom X Z).add_assoc, ab_add_neg_cancel, ab_add_zero, (C.Hom X Z).zero_add] at h2
  exact h2

private theorem addCat_comp_neg_right (C : AddCat) {X Y Z : C.Obj}
    (g : (C.Hom Y Z).Carrier) (f : (C.Hom X Y).Carrier) :
    C.comp g ((C.Hom X Y).neg f) = (C.Hom X Z).neg (C.comp g f) := by
  have h : (C.Hom X Z).add (C.comp g ((C.Hom X Y).neg f)) (C.comp g f) = (C.Hom X Z).zero := by
    rw [← C.comp_add_right, (C.Hom X Y).neg_add_cancel, addCat_comp_zero_right]
  have h2 := congrArg (fun z => (C.Hom X Z).add z ((C.Hom X Z).neg (C.comp g f))) h
  rw [(C.Hom X Z).add_assoc, ab_add_neg_cancel, ab_add_zero, (C.Hom X Z).zero_add] at h2
  exact h2

/-! ### Part 1: Cross-Effect Idempotent & Additivity Characterization -/

private theorem part1_cross_effect (C D : AddCat) (F : ReducedFunctor C D) :
    (∀ X Y : C.Obj,
      let e := crossEffectIdem F X Y
      let p₁ := F.map (C.comp (C.inl X Y) (C.fst X Y))
      let p₂ := F.map (C.comp (C.inr X Y) (C.snd X Y))
      D.comp e e = e ∧
      D.comp p₁ e = (D.Hom _ _).zero ∧ D.comp e p₁ = (D.Hom _ _).zero ∧
      D.comp p₂ e = (D.Hom _ _).zero ∧ D.comp e p₂ = (D.Hom _ _).zero) ∧
    (IsAdditiveFunctor F ↔ ∀ X Y : C.Obj, crossEffectIdem F X Y = (D.Hom _ _).zero) := by
  constructor
  · intro X Y
    let e := crossEffectIdem F X Y
    let p₁ := F.map (C.comp (C.inl X Y) (C.fst X Y))
    let p₂ := F.map (C.comp (C.inr X Y) (C.snd X Y))
    have hp11 : D.comp p₁ p₁ = p₁ := by
      dsimp only [p₁]
      rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.fst X Y) (C.inl X Y), C.fst_inl, C.id_comp]
    have hp22 : D.comp p₂ p₂ = p₂ := by
      dsimp only [p₂]
      rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.snd X Y) (C.inr X Y), C.snd_inr, C.id_comp]
    have hp12 : D.comp p₁ p₂ = (D.Hom _ _).zero := by
      dsimp only [p₁, p₂]
      rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.fst X Y) (C.inr X Y), C.fst_inr,
          addCat_comp_zero_left, addCat_comp_zero_right, F.map_zero]
    have hp21 : D.comp p₂ p₁ = (D.Hom _ _).zero := by
      dsimp only [p₁, p₂]
      rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.snd X Y) (C.inl X Y), C.snd_inl,
          addCat_comp_zero_left, addCat_comp_zero_right, F.map_zero]
    have hp1e : D.comp p₁ e = (D.Hom _ _).zero := by
      dsimp only [e, crossEffectIdem]
      rw [D.comp_add_right, D.comp_id, addCat_comp_neg_right, D.comp_add_right,
          hp11, hp12, ab_add_zero, ab_add_neg_cancel]
    have hep1 : D.comp e p₁ = (D.Hom _ _).zero := by
      dsimp only [e, crossEffectIdem]
      rw [D.comp_add_left, D.id_comp, addCat_comp_neg_left, D.comp_add_left,
          hp11, hp21, ab_add_zero, ab_add_neg_cancel]
    have hp2e : D.comp p₂ e = (D.Hom _ _).zero := by
      dsimp only [e, crossEffectIdem]
      rw [D.comp_add_right, D.comp_id, addCat_comp_neg_right, D.comp_add_right,
          hp21, hp22, (D.Hom _ _).zero_add, ab_add_neg_cancel]
    have hep2 : D.comp e p₂ = (D.Hom _ _).zero := by
      dsimp only [e, crossEffectIdem]
      rw [D.comp_add_left, D.id_comp, addCat_comp_neg_left, D.comp_add_left,
          hp12, hp22, (D.Hom _ _).zero_add, ab_add_neg_cancel]
    have hee : D.comp e e = e := by
      change D.comp ((D.Hom _ _).add (D.id _) ((D.Hom _ _).neg ((D.Hom _ _).add p₁ p₂))) e = e
      rw [D.comp_add_left, D.id_comp, addCat_comp_neg_left, D.comp_add_left,
          hp1e, hp2e, (D.Hom _ _).zero_add, ab_neg_zero, ab_add_zero]
    exact ⟨hee, hp1e, hep1, hp2e, hep2⟩
  · constructor
    · intro hadd X Y
      dsimp only [crossEffectIdem]
      rw [← hadd, C.biprod_id, F.map_id, ab_add_neg_cancel]
    · intro hzero X Y f g
      have hid : D.id (F.obj (C.biproduct X X)) =
          (D.Hom _ _).add (F.map (C.comp (C.inl X X) (C.fst X X)))
                          (F.map (C.comp (C.inr X X) (C.snd X X))) :=
        ab_sub_eq_zero _ (hzero X X)
      let diag := (C.Hom X (C.biproduct X X)).add (C.inl X X) (C.inr X X)
      let cod := (C.Hom (C.biproduct X X) Y).add (C.comp f (C.fst X X)) (C.comp g (C.snd X X))
      have hfg : C.comp cod diag = (C.Hom X Y).add f g := by
        dsimp only [cod, diag]
        rw [C.comp_add_right, C.comp_add_left, C.comp_add_left,
            C.comp_assoc, C.fst_inl, C.comp_id,
            C.comp_assoc, C.snd_inl, addCat_comp_zero_right, ab_add_zero,
            C.comp_assoc, C.fst_inr, addCat_comp_zero_right, (C.Hom X Y).zero_add,
            C.comp_assoc, C.snd_inr, C.comp_id]
      have h1 : C.comp cod (C.inl X X) = f := by
        dsimp only [cod]
        rw [C.comp_add_left, C.comp_assoc, C.fst_inl, C.comp_id,
            C.comp_assoc, C.snd_inl, addCat_comp_zero_right, ab_add_zero]
      have h2 : C.comp cod (C.inr X X) = g := by
        dsimp only [cod]
        rw [C.comp_add_left, C.comp_assoc, C.fst_inr, addCat_comp_zero_right, (C.Hom X Y).zero_add,
            C.comp_assoc, C.snd_inr, C.comp_id]
      have h3 : C.comp (C.fst X X) diag = C.id X := by
        dsimp only [diag]
        rw [C.comp_add_right, C.fst_inl, C.fst_inr, ab_add_zero]
      have h4 : C.comp (C.snd X X) diag = C.id X := by
        dsimp only [diag]
        rw [C.comp_add_right, C.snd_inl, C.snd_inr, (C.Hom X X).zero_add]
      rw [← hfg, F.map_comp, ← D.comp_id (F.map cod), hid, D.comp_add_right, D.comp_add_left,
          ← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_comp,
          ← C.comp_assoc cod (C.inl X X), h1, C.comp_assoc f (C.fst X X) diag, h3, C.comp_id,
          ← C.comp_assoc cod (C.inr X X), h2, C.comp_assoc g (C.snd X X) diag, h4, C.comp_id]

/-! ### Part 2: Homotopy-Category Obstruction (`2 : Z0 → Z0` has no cokernel in `Ho(Ch_≥0(ℤ))`) -/

/-- Mapping cone of `2 : Z0 → Z0`: `0 → ℤ --2--> ℤ → 0`. -/
private def coneTwo : ChainCpx where
  obj
    | 0 => intAbGrp
    | 1 => intAbGrp
    | _ + 2 => zeroAbGrp
  d
    | 0 => ⟨fun (x : Int) => Int.add x x, fun (x y : Int) => by change (x + y) + (x + y) = (x + x) + (y + y); omega⟩
    | 1 => ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

/-- Canonical inclusion `Z0 → coneTwo`. -/
private def incConeTwo : ChainMap Z0 coneTwo where
  f
    | 0 => ⟨fun x => x, fun _ _ => rfl⟩
    | 1 => ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

/-- Canonical projection `coneTwo → chSusp Z0`. -/
private def projConeTwo : ChainMap coneTwo (chSusp Z0) where
  f
    | 0 => ⟨fun _ => (), fun _ _ => rfl⟩
    | 1 => ⟨fun x => x, fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

private theorem part2_no_ho_cokernel :
    ¬ ∃ (Q : ChainCpx) (q : ChainMap Z0 Q), IsHoCokernel mulTwoZ0 q := by
  rintro ⟨Q, q, hq2, huniv⟩
  -- Step 1: incConeTwo ∘ mulTwoZ0 ~ 0
  have hg2 : ChainHomotopic (chainComp incConeTwo mulTwoZ0) (chainZero Z0 coneTwo) := by
    refine ⟨fun n => match n with
      | 0 => ⟨fun x => x, fun _ _ => rfl⟩
      | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩, ?_, ?_⟩
    · intro (x : Int); change (x + x) + -(0 : Int) = x + x; omega
    · intro n x; cases n with
      | zero => rfl
      | succ _ => rfl
  obtain ⟨⟨u, huq⟩, _⟩ := huniv coneTwo incConeTwo hg2
  -- Step 2: (projConeTwo ∘ u) ∘ q ~ 0
  have hpuq : ChainHomotopic (chainComp (chainComp projConeTwo u) q) (chainZero Z0 (chSusp Z0)) := by
    obtain ⟨k, hk0, hk1⟩ := huq
    refine ⟨fun n => ⟨fun x => (projConeTwo.f (n + 1)).toFun ((k n).toFun x),
      fun x y => by rw [(k n).map_add, (projConeTwo.f (n + 1)).map_add]⟩, ?_, ?_⟩
    · intro x; rfl
    · intro n x
      cases n with
      | zero => exact hk1 0 x
      | succ _ => rfl
  -- Step 3: By uniqueness for 0 : Z0 → chSusp Z0, projConeTwo ∘ u ~ 0
  have h02 : ChainHomotopic (chainComp (chainZero Z0 (chSusp Z0)) mulTwoZ0) (chainZero Z0 (chSusp Z0)) :=
    ⟨fun n => ⟨fun _ => ((chSusp Z0).obj (n + 1)).zero, fun _ _ => (((chSusp Z0).obj (n + 1)).zero_add _).symm⟩,
     fun _ => rfl,
     fun n _ => by cases n with | zero => rfl | succ _ => rfl⟩
  have h0q : ChainHomotopic (chainComp (chainZero Q (chSusp Z0)) q) (chainZero Z0 (chSusp Z0)) :=
    ⟨fun n => ⟨fun _ => ((chSusp Z0).obj (n + 1)).zero, fun _ _ => (((chSusp Z0).obj (n + 1)).zero_add _).symm⟩,
     fun _ => rfl,
     fun n _ => by cases n with | zero => rfl | succ _ => rfl⟩
  have hpu0 : ChainHomotopic (chainComp projConeTwo u) (chainZero Q (chSusp Z0)) :=
    (huniv (chSusp Z0) (chainZero Z0 (chSusp Z0)) h02).2 _ _ hpuq h0q
  -- Step 4: Extract the parity contradiction!
  obtain ⟨h, _, hh1⟩ := hpu0
  obtain ⟨k, hk0, _⟩ := huq
  obtain ⟨s, hs0, _⟩ := hq2
  let oneZ : (Z0.obj 0).Carrier := (1 : Int)
  let uq1 : Int := (u.f 0).toFun ((q.f 0).toFun oneZ)
  let k1 : Int := (k 0).toFun oneZ
  let us1 : Int := (u.f 1).toFun ((s 0).toFun oneZ)
  let hq1 : Int := (h 0).toFun ((q.f 0).toFun oneZ)
  have h_odd : uq1 + -(1 : Int) = k1 + k1 := hk0 oneZ
  have h_q2 : (q.f 0).toFun ((Z0.obj 0).add oneZ oneZ) = (Q.d 0).toFun ((s 0).toFun oneZ) := by
    have h1 := hs0 oneZ
    dsimp only [chainComp, mulTwoZ0, chainZero] at h1
    rw [ab_neg_zero, ab_add_zero] at h1
    exact h1
  have h_u1_eq : uq1 = us1 := by
    have h1 := congrArg (u.f 0).toFun h_q2
    rw [(q.f 0).map_add, (u.f 0).map_add, ← u.comm 0] at h1
    change uq1 + uq1 = us1 + us1 at h1
    omega
  have h_even : us1 = hq1 + hq1 := by
    have h1 := hh1 0 ((s 0).toFun oneZ)
    dsimp only [chainComp, projConeTwo, chSusp, Z0, chainZero] at h1
    rw [← h_q2, (q.f 0).map_add, (h 0).map_add] at h1
    change us1 + -(0 : Int) = (0 : Int) + (hq1 + hq1) at h1
    omega
  omega

/-! ### Part 3a: Coincidence on Additive Suspension-Commuting Functors -/

private theorem iterLoopMap_bijective : ∀ (k : Nat) {X Y : ChainCpx} (f : ChainMap X Y),
    (∀ n, IsBijective (f.f n).toFun) → ∀ n, IsBijective ((iterLoopMap k f).f n).toFun
  | 0, _, _, _, hf, n => hf n
  | k + 1, _, _, f, hf, n => iterLoopMap_bijective k (chLoopMap f) (fun m => hf (m + 1)) n

private theorem iterLoopMap_zero : ∀ (k : Nat) (X Y : ChainCpx) (n : Nat)
    (x : ((iterLoop k X).obj n).Carrier),
    ((iterLoopMap k (chainZero X Y)).f n).toFun x = ((iterLoop k Y).obj n).zero
  | 0, _, _, _, _ => rfl
  | k + 1, X, Y, n, x => iterLoopMap_zero k (chLoop X) (chLoop Y) n x

private theorem part3a_coincidence (F : ChFunctor) (A : GoodwillieAssembly F)
    (hcr : ∀ X Y, chCrossEffectIdem F X Y = chainZero _ _)
    (hα : ∀ X n, IsBijective ((A.α X).f n).toFun)
    (X : ChainCpx) (n : Nat) :
    JM1IsIdentityAt F X n ∧ G1IsIdentityAt F A X n := by
  constructor
  · intro w
    dsimp only [jmCounit, chainComp]
    rw [hcr X X]
    exact abHom_map_zero ((F.map (chFold X)).f n)
  · intro k
    exact iterLoopMap_bijective k (A.α (iterSusp k X)) (hα (iterSusp k X)) n

/-! ### Part 3b: Concrete Non-Additive Quadratic Functor `T₂` -/

/-- Scalar multiplication of an integer on an `AbGrp`. -/
private def abNSmul (G : AbGrp) : Nat → G.Carrier → G.Carrier
  | 0, _ => G.zero
  | k + 1, x => G.add x (abNSmul G k x)

private theorem abNSmul_zero_right (G : AbGrp) (n : Nat) : abNSmul G n G.zero = G.zero := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp only [abNSmul]; rw [ih, G.zero_add]

private def abZSmul (G : AbGrp) : Int → G.Carrier → G.Carrier
  | Int.ofNat n, x => abNSmul G n x
  | Int.negSucc k, x => G.neg (abNSmul G (k + 1) x)

private theorem abZSmul_zero_right (G : AbGrp) (c : Int) : abZSmul G c G.zero = G.zero := by
  cases c with
  | ofNat n => exact abNSmul_zero_right G n
  | negSucc k => dsimp only [abZSmul]; rw [abNSmul_zero_right, ab_neg_zero]

private theorem abZSmul_neg_left (G : AbGrp) (c : Int) (x : G.Carrier) :
    abZSmul G (-c) x = G.neg (abZSmul G c x) := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => exact (ab_neg_zero G).symm
    | succ k => rfl
  | negSucc k =>
    dsimp only [abZSmul]
    have hneg : ∀ y : G.Carrier, G.neg (G.neg y) = y := fun y => by
      have h1 : G.add (G.neg (G.neg y)) (G.add (G.neg y) y) = G.add (G.neg (G.neg y)) G.zero := by rw [G.neg_add_cancel]
      rw [← G.add_assoc, G.neg_add_cancel, G.zero_add, ab_add_zero] at h1
      exact h1.symm
    exact (hneg _).symm

/-- Evaluate a pointed binary map `F : G × G → M` on a formal linear combination. -/
private def quadEval {G M : AbGrp} (F : G.Carrier → G.Carrier → M.Carrier) :
    List (Int × G.Carrier × G.Carrier) → M.Carrier
  | [] => M.zero
  | (c, x, y) :: r => M.add (abZSmul M c (F x y)) (quadEval F r)

private theorem quadEval_append {G M : AbGrp} (F : G.Carrier → G.Carrier → M.Carrier)
    (l₁ l₂ : List (Int × G.Carrier × G.Carrier)) :
    quadEval F (l₁ ++ l₂) = M.add (quadEval F l₁) (quadEval F l₂) := by
  induction l₁ with
  | nil => exact (M.zero_add _).symm
  | cons p r ih => dsimp only [List.cons_append, quadEval]; rw [ih, M.add_assoc]

private theorem quadEval_neg {G M : AbGrp} (F : G.Carrier → G.Carrier → M.Carrier)
    (l : List (Int × G.Carrier × G.Carrier)) :
    quadEval F (l.map (fun t => (-t.1, t.2.1, t.2.2))) = M.neg (quadEval F l) := by
  induction l with
  | nil => exact (ab_neg_zero M).symm
  | cons p r ih =>
    simp only [List.map_cons, quadEval]
    rw [ih, abZSmul_neg_left, ab_neg_add]

private def quadSetoid (G : AbGrp) : Setoid (List (Int × G.Carrier × G.Carrier)) where
  r l₁ l₂ := ∀ (M : AbGrp) (F : G.Carrier → G.Carrier → M.Carrier),
    (∀ y, F G.zero y = M.zero) → (∀ x, F x G.zero = M.zero) →
    quadEval F l₁ = quadEval F l₂
  iseqv :=
    { refl := fun _ _ _ _ _ => rfl
      symm := fun h M F h1 h2 => (h M F h1 h2).symm
      trans := fun h1 h2 M F hz1 hz2 => (h1 M F hz1 hz2).trans (h2 M F hz1 hz2) }

private def quadAbGrp (G : AbGrp) : AbGrp where
  Carrier := Quotient (quadSetoid G)
  zero := Quotient.mk (quadSetoid G) []
  add := Quotient.lift₂ (fun l₁ l₂ => Quotient.mk (quadSetoid G) (l₁ ++ l₂))
    (fun l₁ l₂ r₁ r₂ h1 h2 => Quotient.sound (fun M F hz1 hz2 => by
      rw [quadEval_append, quadEval_append, h1 M F hz1 hz2, h2 M F hz1 hz2]))
  neg := Quotient.lift (fun l => Quotient.mk (quadSetoid G) (l.map (fun t => (-t.1, t.2.1, t.2.2))))
    (fun l₁ l₂ h => Quotient.sound (fun M F hz1 hz2 => by
      rw [quadEval_neg, quadEval_neg, h M F hz1 hz2]))
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun l₁ l₂ l₃ =>
    Quotient.sound (fun M F _ _ => by simp only [quadEval_append, M.add_assoc])
  add_comm := fun a b => Quotient.inductionOn₂ a b fun l₁ l₂ =>
    Quotient.sound (fun M F _ _ => by simp only [quadEval_append, M.add_comm])
  zero_add := fun a => Quotient.inductionOn a fun l =>
    Quotient.sound (fun M F _ _ => rfl)
  neg_add_cancel := fun a => Quotient.inductionOn a fun l =>
    Quotient.sound (fun M F _ _ => by rw [quadEval_append, quadEval_neg, M.neg_add_cancel]; rfl)

private def quadMap {G H : AbGrp} (φ : AbHom G H) : AbHom (quadAbGrp G) (quadAbGrp H) where
  toFun := Quotient.lift (fun l => Quotient.mk (quadSetoid H) (l.map (fun t => (t.1, φ.toFun t.2.1, φ.toFun t.2.2))))
    (fun l₁ l₂ h => Quotient.sound (fun M F hz1 hz2 => by
      have hev : ∀ l, quadEval F (l.map (fun t => (t.1, φ.toFun t.2.1, φ.toFun t.2.2))) =
          quadEval (fun x y => F (φ.toFun x) (φ.toFun y)) l := fun l => by
        induction l with | nil => rfl | cons p r ih => simp only [List.map_cons, quadEval]; rw [ih]
      rw [hev, hev]
      exact h M (fun x y => F (φ.toFun x) (φ.toFun y))
        (fun y => by rw [abHom_map_zero, hz1]) (fun x => by rw [abHom_map_zero, hz2])))
  map_add := fun a b => Quotient.inductionOn₂ a b fun l₁ l₂ =>
    Quotient.sound (fun M F _ _ => by rw [List.map_append, quadEval_append])

private def T2Obj (X : ChainCpx) : ChainCpx where
  obj
    | 0 => quadAbGrp (X.obj 0)
    | _ + 1 => zeroAbGrp
  d
    | 0 => ⟨fun _ => (quadAbGrp (X.obj 0)).zero, fun _ _ => ((quadAbGrp (X.obj 0)).zero_add _).symm⟩
    | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ => rfl
    | _ + 1, _ => rfl

private theorem abHom_ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

private theorem chainMap_ext {X Y : ChainCpx} {f g : ChainMap X Y}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f; cases g; congr; funext n; exact abHom_ext (h n)

private def T2Functor : ChFunctor where
  obj := T2Obj
  map {X Y} φ :=
    { f := fun n => match n with
        | 0 => quadMap (φ.f 0)
        | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩
      comm := fun n _ => match n with
        | 0 => (abHom_map_zero (quadMap (φ.f 0))).symm
        | _ + 1 => rfl }
  map_id X := chainMap_ext fun n q => by
    cases n with
    | zero =>
      refine Quotient.inductionOn q fun l => Quotient.sound (fun M F _ _ => by
        induction l with | nil => rfl | cons p r ih => simp only [List.map_cons, quadEval, chainId] at ih ⊢; rw [ih])
    | succ _ => rfl
  map_comp {X Y Z} g f := chainMap_ext fun n q => by
    cases n with
    | zero =>
      refine Quotient.inductionOn q fun l => Quotient.sound (fun M F _ _ => by
        rw [List.map_map]; rfl)
    | succ _ => rfl
  map_zero X Y := chainMap_ext fun n q => by
    cases n with
    | zero =>
      refine Quotient.inductionOn q fun l => Quotient.sound (fun M F hz1 _ => by
        induction l with
        | nil => rfl
        | cons p r ih =>
          simp only [List.map_cons, quadEval, chainZero] at ih ⊢
          rw [hz1, abZSmul_zero_right, M.zero_add, ih])
    | succ _ => rfl

private def T2Assembly : GoodwillieAssembly T2Functor where
  α X := chainZero (T2Functor.obj X) (chLoop (T2Functor.obj (chSusp X)))
  nat _ := chainMap_ext fun _ _ => rfl

private theorem part3b_T2 :
    ∃ (T₂ : ChFunctor) (A : GoodwillieAssembly T₂),
      chCrossEffectIdem T₂ Z0 Z0 ≠ chainZero _ _ ∧
      ∀ X n, JM1VanishesAt T₂ X n ∧ G1VanishesAt T₂ A X n := by
  refine ⟨T2Functor, T2Assembly, ?_, ?_⟩
  · intro heq
    let w : ((T2Functor.obj (chBiprod Z0 Z0)).obj 0).Carrier :=
      Quotient.mk (quadSetoid (abBiprod intAbGrp intAbGrp)) [(1, ((1 : Int), (0 : Int)), ((0 : Int), (1 : Int)))]
    have hw := congrArg (fun φ : ChainMap _ _ => ((φ.f 0).toFun w)) heq
    have hzero : ((chCrossEffectIdem T2Functor Z0 Z0).f 0).toFun w = (quadAbGrp (abBiprod intAbGrp intAbGrp)).zero := hw
    have hexact := Quotient.exact hzero intAbGrp (fun p q => Int.mul p.1 q.2)
      (fun y => Int.zero_mul y.2) (fun x => Int.mul_zero x.1)
    change (1 : Int) = 0 at hexact
    omega
  · intro X n
    constructor
    · -- JM1VanishesAt T2Functor X n
      cases n with
      | succ m =>
        intro y; refine ⟨(), by cases y; rfl⟩
      | zero =>
        intro y
        refine Quotient.inductionOn y fun l => ?_
        let w : ((T2Functor.obj (chBiprod X X)).obj 0).Carrier :=
          Quotient.mk (quadSetoid (abBiprod (X.obj 0) (X.obj 0)))
            (l.map (fun t => (t.1, (t.2.1, (X.obj 0).zero), ((X.obj 0).zero, t.2.2))))
        refine ⟨w, Quotient.sound (fun M F hz1 hz2 => ?_)⟩
        dsimp only [jmCounit, chCrossEffectIdem, chainComp, chainAdd, chainNeg, chainId,
                    T2Functor, T2Obj, quadMap, quadAbGrp, chInl, chInr, chFst, chSnd, chFold, chBiprod, abBiprod]
        change quadEval F
          (List.map (fun t : Int × ((X.obj 0).Carrier × (X.obj 0).Carrier) × ((X.obj 0).Carrier × (X.obj 0).Carrier) =>
              (t.1, (X.obj 0).add t.2.1.1 t.2.1.2, (X.obj 0).add t.2.2.1 t.2.2.2))
            (List.map (fun t => (t.1, (t.2.1, (X.obj 0).zero), ((X.obj 0).zero, t.2.2))) l ++
              List.map (fun t => (-t.1, t.2.1, t.2.2))
                (List.map (fun t => (t.1, (t.2.1.1, (X.obj 0).zero), (t.2.2.1, (X.obj 0).zero)))
                  (List.map (fun t => (t.1, (t.2.1, (X.obj 0).zero), ((X.obj 0).zero, t.2.2))) l) ++
                 List.map (fun t => (t.1, ((X.obj 0).zero, t.2.1.2), ((X.obj 0).zero, t.2.2.2)))
                  (List.map (fun t => (t.1, (t.2.1, (X.obj 0).zero), ((X.obj 0).zero, t.2.2))) l)))) = quadEval F l
        rw [List.map_append, List.map_append, List.map_append, quadEval_append, quadEval_append]
        have h1 : quadEval F (List.map (fun t => (t.1, (X.obj 0).add t.2.1.1 t.2.1.2, (X.obj 0).add t.2.2.1 t.2.2.2))
            (List.map (fun t => (t.1, (t.2.1, (X.obj 0).zero), ((X.obj 0).zero, t.2.2))) l)) = quadEval F l := by
          induction l with
          | nil => rfl
          | cons p r ih => simp only [List.map_cons, quadEval]; rw [ab_add_zero, (X.obj 0).zero_add, ih]
        have h2 : quadEval F (List.map (fun t => (t.1, (X.obj 0).add t.2.1.1 t.2.1.2, (X.obj 0).add t.2.2.1 t.2.2.2))
            (List.map (fun t => (-t.1, t.2.1, t.2.2))
              (List.map (fun t => (t.1, (t.2.1.1, (X.obj 0).zero), (t.2.2.1, (X.obj 0).zero)))
                (List.map (fun t => (t.1, (t.2.1, (X.obj 0).zero), ((X.obj 0).zero, t.2.2))) l)))) = M.zero := by
          clear h1 w
          induction l with
          | nil => rfl
          | cons p r ih => simp only [List.map_cons, quadEval]; rw [(X.obj 0).zero_add, hz2, abZSmul_zero_right, M.zero_add, ih]
        have h3 : quadEval F (List.map (fun t => (t.1, (X.obj 0).add t.2.1.1 t.2.1.2, (X.obj 0).add t.2.2.1 t.2.2.2))
            (List.map (fun t => (-t.1, t.2.1, t.2.2))
              (List.map (fun t => (t.1, ((X.obj 0).zero, t.2.1.2), ((X.obj 0).zero, t.2.2.2)))
                (List.map (fun t => (t.1, (t.2.1, (X.obj 0).zero), ((X.obj 0).zero, t.2.2))) l)))) = M.zero := by
          clear h1 h2 w
          induction l with
          | nil => rfl
          | cons p r ih => simp only [List.map_cons, quadEval]; rw [(X.obj 0).zero_add, hz1, abZSmul_zero_right, M.zero_add, ih]
        rw [h1, h2, h3, M.zero_add, ab_add_zero]
    · -- G1VanishesAt T2Functor T2Assembly X n
      intro k y
      refine ⟨1, iterLoopMap_zero k _ _ n y⟩

/-! ### Part 4: Sharpness (`τ₀` = 0-truncation) -/

private def trunc0Obj (X : ChainCpx) : ChainCpx where
  obj
    | 0 => X.obj 0
    | _ + 1 => zeroAbGrp
  d
    | 0 => ⟨fun _ => (X.obj 0).zero, fun _ _ => ((X.obj 0).zero_add _).symm⟩
    | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ => rfl
    | _ + 1, _ => rfl

private def trunc0Functor : ChFunctor where
  obj := trunc0Obj
  map {X Y} φ :=
    { f := fun n => match n with
        | 0 => φ.f 0
        | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩
      comm := fun n _ => match n with
        | 0 => (abHom_map_zero (φ.f 0)).symm
        | _ + 1 => rfl }
  map_id X := chainMap_ext fun n x => by cases n <;> rfl
  map_comp _ _ := chainMap_ext fun n x => by cases n <;> rfl
  map_zero _ _ := chainMap_ext fun n x => by cases n <;> rfl

private def trunc0Assembly : GoodwillieAssembly trunc0Functor where
  α X := chainZero (trunc0Functor.obj X) (chLoop (trunc0Functor.obj (chSusp X)))
  nat _ := chainMap_ext fun _ _ => rfl

private theorem part4_sharpness :
    ∃ (τ₀ : ChFunctor) (A : GoodwillieAssembly τ₀),
      (∀ X Y, chCrossEffectIdem τ₀ X Y = chainZero _ _) ∧
      (∀ X n, JM1IsIdentityAt τ₀ X n) ∧
      ¬ JM1VanishesAt τ₀ Z0 0 ∧
      G1VanishesAt τ₀ A Z0 0 := by
  have hcr : ∀ X Y, chCrossEffectIdem trunc0Functor X Y = chainZero _ _ := by
    intro X Y
    refine chainMap_ext fun n p => ?_
    cases n with
    | zero =>
      dsimp only [chCrossEffectIdem, chainAdd, chainNeg, chainId, chainComp, chInl, chInr, chFst, chSnd,
                  trunc0Functor, trunc0Obj, chBiprod, abBiprod, chainZero]
      exact Prod.ext
        (by rw [ab_add_zero, ab_add_neg_cancel])
        (by rw [(Y.obj 0).zero_add, ab_add_neg_cancel])
    | succ _ => rfl
  have hjm : ∀ X n, JM1IsIdentityAt trunc0Functor X n := by
    intro X n w
    dsimp only [jmCounit, chainComp]
    rw [hcr X X]
    exact abHom_map_zero ((trunc0Functor.map (chFold X)).f n)
  refine ⟨trunc0Functor, trunc0Assembly, hcr, hjm, ?_, ?_⟩
  · intro hvan
    obtain ⟨w, hw⟩ := hvan (1 : Int)
    have h0 := hjm Z0 0 w
    rw [h0] at hw
    change (0 : Int) = 1 at hw
    omega
  · intro k y
    refine ⟨1, iterLoopMap_zero k _ _ 0 y⟩

end OMA.S_mo_313189

theorem OMA.solution : type_of% @OMA.S_mo_313189.main :=
  ⟨OMA.S_mo_313189.part1_cross_effect,
   OMA.S_mo_313189.part2_no_ho_cokernel,
   OMA.S_mo_313189.part3a_coincidence,
   OMA.S_mo_313189.part3b_T2,
   OMA.S_mo_313189.part4_sharpness⟩
