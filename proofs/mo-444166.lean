import OMAStatements.S_mo_444166

open OMA.S_mo_444166

/-! ### Module helpers (including `add_comm` from `ModData` axioms) -/

private lemma mod_neg_add {R : CRingData} (M : ModData R) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  have h1 : M.add (M.neg x) (M.add x (M.neg x)) = M.neg x := by
    rw [M.add_neg, M.add_zero]
  have h2 : M.add (M.add (M.neg x) x) (M.neg x) = M.neg x := by
    rw [M.add_assoc]; exact h1
  have h3 := congrArg (fun z => M.add z (M.neg (M.neg x))) h2
  rw [M.add_assoc, M.add_neg, M.add_zero] at h3
  exact h3

private lemma mod_add_comm {R : CRingData} (M : ModData R) (x y : M.Carrier) :
    M.add x y = M.add y x := by
  have h1 : M.smul (R.add R.one R.one) (M.add x y) = M.add (M.add x y) (M.add x y) := by
    rw [M.add_smul, M.one_smul]
  have h2 : M.smul (R.add R.one R.one) (M.add x y) = M.add (M.add x x) (M.add y y) := by
    rw [M.smul_add, M.add_smul, M.add_smul, M.one_smul, M.one_smul]
  have h3 : M.add x (M.add (M.add y x) y) = M.add x (M.add (M.add x y) y) := by
    calc M.add x (M.add (M.add y x) y)
        = M.add (M.add x y) (M.add x y) := by rw [M.add_assoc x y (M.add x y), ← M.add_assoc y x y]
      _ = M.add (M.add x x) (M.add y y) := h1.symm.trans h2
      _ = M.add x (M.add (M.add x y) y) := by rw [M.add_assoc x x (M.add y y), ← M.add_assoc x y y]
  have h4 := congrArg (M.add (M.neg x)) h3
  rw [← M.add_assoc, mod_neg_add, M.zero_add, ← M.add_assoc, mod_neg_add, M.zero_add] at h4
  have h5 := congrArg (fun z => M.add z (M.neg y)) h4
  rw [M.add_assoc, M.add_neg, M.add_zero, M.add_assoc, M.add_neg, M.add_zero] at h5
  exact h5.symm

private lemma mod_hom_map_neg {R : CRingData} {M N : ModData R} (f : ModHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h : N.add (f.toFun x) (f.toFun (M.neg x)) = N.zero := by
    rw [← f.map_add, M.add_neg, f.map_zero]
  have h2 := congrArg (N.add (N.neg (f.toFun x))) h
  rw [← N.add_assoc, mod_neg_add, N.zero_add, N.add_zero] at h2
  exact h2

private lemma finSum_zero {R : CRingData} (M : ModData R) :
    ∀ (m : Nat), finSum M (fun _ : Fin m => M.zero) = M.zero
  | 0 => rfl
  | m + 1 => by
    simp only [finSum, finSum_zero M m, M.add_zero]

private lemma finSum_add {R : CRingData} (M : ModData R) :
    ∀ {m : Nat} (f g : Fin m → M.Carrier),
      finSum M (fun i => M.add (f i) (g i)) = M.add (finSum M f) (finSum M g)
  | 0, _, _ => (M.add_zero M.zero).symm
  | m + 1, f, g => by
    simp only [finSum, finSum_add M]
    rw [M.add_assoc, M.add_assoc]
    congr 1
    rw [← M.add_assoc, mod_add_comm M (finSum M _), M.add_assoc]

private lemma finSum_smul {R : CRingData} (M : ModData R) (r : R.Carrier) :
    ∀ {m : Nat} (f : Fin m → M.Carrier),
      finSum M (fun i => M.smul r (f i)) = M.smul r (finSum M f)
  | 0, _ => (M.smul_zero r).symm
  | m + 1, f => by
    simp only [finSum, finSum_smul M r, M.smul_add]

private lemma finSum_map {R : CRingData} {M N : ModData R} (φ : ModHom M N) :
    ∀ {m : Nat} (f : Fin m → M.Carrier),
      φ.toFun (finSum M f) = finSum N (fun i => φ.toFun (f i))
  | 0, _ => φ.map_zero
  | m + 1, f => by
    simp only [finSum, φ.map_add, finSum_map φ]

private lemma finSum_bilin_left {R : CRingData} {M N P : ModData R} (b : BilinMap M N P) (y : N.Carrier) :
    ∀ {m : Nat} (f : Fin m → M.Carrier),
      b.toFun (finSum M f) y = finSum P (fun i => b.toFun (f i) y)
  | 0, _ => b.map_zero_left y
  | m + 1, f => by
    simp only [finSum, b.map_add_left, finSum_bilin_left b y]

private lemma finSum_bilin_right {R : CRingData} {M N P : ModData R} (b : BilinMap M N P) (x : M.Carrier) :
    ∀ {m : Nat} (f : Fin m → N.Carrier),
      b.toFun x (finSum N f) = finSum P (fun i => b.toFun x (f i))
  | 0, _ => b.map_zero_right x
  | m + 1, f => by
    simp only [finSum, b.map_add_right, finSum_bilin_right b x]

private lemma finSum_congr {R : CRingData} (M : ModData R) :
    ∀ {m : Nat} (f g : Fin m → M.Carrier), (∀ i, f i = g i) → finSum M f = finSum M g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [finSum, finSum_congr M _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨m, Nat.lt_succ_self m⟩]

private def modHomComp {R : CRingData} {M N P : ModData R} (f : ModHom N P) (g : ModHom M N) :
    ModHom M P where
  toFun := fun x => f.toFun (g.toFun x)
  map_zero := by rw [g.map_zero, f.map_zero]
  map_add := fun x y => by rw [g.map_add, f.map_add]
  map_smul := fun r x => by rw [g.map_smul, f.map_smul]

private def modHomId {R : CRingData} (M : ModData R) : ModHom M M where
  toFun := id
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-! ### Part 1: Proper-`X` baseline (Chriss-Ginzburg) -/

private lemma part1 (R : CRingData) (KX KY KXY : ModData R) (T : TensorProd KX KY)
    (D : ProperXDecompData KX KY KXY) :
    ∃ Ψ : ModHom KXY T.toMod,
      (∀ t : T.toMod.Carrier, Ψ.toFun ((kunnethMap T D.extProd).toFun t) = t) ∧
      (∀ α : KXY.Carrier, (kunnethMap T D.extProd).toFun (Ψ.toFun α) = α) := by
  let Ψ : ModHom KXY T.toMod := {
    toFun := fun α => finSum T.toMod (fun i => T.tmul.toFun (D.diagLeft i) ((D.pushSlice i).toFun α))
    map_zero := by
      rw [finSum_congr T.toMod _ (fun _ => T.toMod.zero) (fun i => by
        rw [(D.pushSlice i).map_zero, T.tmul.map_zero_right]), finSum_zero]
    map_add := fun α β => by
      rw [finSum_congr T.toMod _ _ (fun i => by
        rw [(D.pushSlice i).map_add, T.tmul.map_add_right]), finSum_add]
    map_smul := fun r α => by
      rw [finSum_congr T.toMod _ _ (fun i => by
        rw [(D.pushSlice i).map_smul, T.tmul.map_smul_right]), finSum_smul]
  }
  refine ⟨Ψ, ?_, ?_⟩
  · intro t
    exact T.lift_unique T.toMod (modHomComp Ψ (kunnethMap T D.extProd)) (modHomId T.toMod) (fun u v => by
      dsimp only [modHomComp, modHomId, id, kunnethMap, Ψ]
      rw [T.lift_tmul]
      rw [finSum_congr T.toMod _ (fun i => T.tmul.toFun (KX.smul (D.eulerSlice i u) (D.diagLeft i)) v) (fun i => by
        rw [D.proj_formula, T.tmul.map_smul_right, T.tmul.map_smul_left])]
      rw [← finSum_bilin_left T.tmul v, D.diag_repro_X]) t
  · intro α
    dsimp only [Ψ, kunnethMap]
    rw [finSum_map]
    rw [finSum_congr KXY _ (fun i => D.extProd.toFun (D.diagLeft i) ((D.pushSlice i).toFun α)) (fun i => by
      rw [T.lift_tmul])]
    exact D.diag_repro_XY α

/-! ### Part 2: Non-proper `X`, proper `Y` (injectivity) -/

private lemma part2 (R : CRingData) (KX KY KXY : ModData R) (T : TensorProd KX KY)
    (D : ProperYDualBasisData KX KY KXY) :
    ∃ Φ : ModHom KXY T.toMod,
      (∀ t : T.toMod.Carrier, Φ.toFun ((kunnethMap T D.extProd).toFun t) = t) ∧
      (∀ t₁ t₂ : T.toMod.Carrier,
        (kunnethMap T D.extProd).toFun t₁ = (kunnethMap T D.extProd).toFun t₂ → t₁ = t₂) := by
  let Φ : ModHom KXY T.toMod := {
    toFun := fun α => finSum T.toMod (fun j => T.tmul.toFun ((D.pushFirst j).toFun α) (D.basisY j))
    map_zero := by
      rw [finSum_congr T.toMod _ (fun _ => T.toMod.zero) (fun j => by
        rw [(D.pushFirst j).map_zero, T.tmul.map_zero_left]), finSum_zero]
    map_add := fun α β => by
      rw [finSum_congr T.toMod _ _ (fun j => by
        rw [(D.pushFirst j).map_add, T.tmul.map_add_left]), finSum_add]
    map_smul := fun r α => by
      rw [finSum_congr T.toMod _ _ (fun j => by
        rw [(D.pushFirst j).map_smul, T.tmul.map_smul_left]), finSum_smul]
  }
  have hleft : ∀ t : T.toMod.Carrier, Φ.toFun ((kunnethMap T D.extProd).toFun t) = t := fun t =>
    T.lift_unique T.toMod (modHomComp Φ (kunnethMap T D.extProd)) (modHomId T.toMod) (fun u v => by
      dsimp only [modHomComp, modHomId, id, kunnethMap, Φ]
      rw [T.lift_tmul]
      rw [finSum_congr T.toMod _ (fun j => T.tmul.toFun u (KY.smul (D.eulerY j v) (D.basisY j))) (fun j => by
        rw [D.proj_formula, T.tmul.map_smul_left, T.tmul.map_smul_right])]
      rw [← finSum_bilin_right T.tmul u, D.dual_basis_Y]) t
  refine ⟨Φ, hleft, fun t₁ t₂ h => ?_⟩
  have := congrArg Φ.toFun h
  rwa [hleft, hleft] at this

/-! ### Part 3: Bass counterexample (`G_m x Y` with nodal curve `Y`) -/

private lemma part3 :
    ∃ T : TensorProd intMod intPairMod,
      (∀ t₁ t₂ : T.toMod.Carrier,
        (kunnethMap T bassExtProd).toFun t₁ = (kunnethMap T bassExtProd).toFun t₂ → t₁ = t₂) ∧
      (∃ α : intTripleMod.Carrier,
        ∀ t : T.toMod.Carrier, (kunnethMap T bassExtProd).toFun t ≠ α) := by
  let tmulPair : BilinMap intMod intPairMod intPairMod := {
    toFun := fun (n : Int) (y : Int × Int) => (n * y.1, n * y.2)
    map_zero_left := fun ⟨a, b⟩ => Prod.ext (Int.zero_mul a) (Int.zero_mul b)
    map_add_left := fun (n₁ n₂ : Int) ⟨a, b⟩ => Prod.ext (Int.add_mul n₁ n₂ a) (Int.add_mul n₁ n₂ b)
    map_smul_left := fun (r n : Int) ⟨a, b⟩ => Prod.ext (Int.mul_assoc r n a) (Int.mul_assoc r n b)
    map_zero_right := fun (n : Int) => Prod.ext (Int.mul_zero n) (Int.mul_zero n)
    map_add_right := fun (n : Int) ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => Prod.ext (Int.mul_add n a₁ a₂) (Int.mul_add n b₁ b₂)
    map_smul_right := fun (r n : Int) ⟨a, b⟩ =>
      Prod.ext
        ((Int.mul_assoc n r a).symm.trans ((congrArg (· * a) (Int.mul_comm n r)).trans (Int.mul_assoc r n a)))
        ((Int.mul_assoc n r b).symm.trans ((congrArg (· * b) (Int.mul_comm n r)).trans (Int.mul_assoc r n b)))
  }
  let oneM : intMod.Carrier := (1 : Int)
  let T : TensorProd intMod intPairMod := {
    toMod := intPairMod
    tmul := tmulPair
    lift := fun P b => {
      toFun := fun y => b.toFun oneM y
      map_zero := b.map_zero_right oneM
      map_add := fun y₁ y₂ => b.map_add_right oneM y₁ y₂
      map_smul := fun r y => b.map_smul_right r oneM y
    }
    lift_tmul := fun P b n y => by
      let r : intRing.Carrier := n
      have h1 : tmulPair.toFun n y = intPairMod.smul r y := rfl
      have h2 : n = intMod.smul r oneM := (Int.mul_one n).symm
      change b.toFun oneM (tmulPair.toFun n y) = b.toFun n y
      rw [h1, b.map_smul_right r oneM y, ← b.map_smul_left r oneM y, ← h2]
    lift_unique := fun P f g h y => by
      have hy : tmulPair.toFun oneM y = y := Prod.ext (Int.one_mul y.1) (Int.one_mul y.2)
      rw [← hy]
      exact h oneM y
  }
  refine ⟨T, ?_, ⟨(0, 0, 1), ?_⟩⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    dsimp [kunnethMap, T, bassExtProd] at h
    have h1 : a₁ = a₂ := by
      have := congrArg Prod.fst h
      simpa [oneM, Int.one_mul] using this
    have h2 : b₁ = b₂ := by
      have := congrArg (fun p => p.2.1) h
      simpa [oneM, Int.one_mul] using this
    exact Prod.ext h1 h2
  · intro t h
    dsimp [kunnethMap, T, bassExtProd] at h
    have h3 : (0 : Int) = 1 := congrArg (fun p => p.2.2) h
    omega

/-! ### Part 4: Obstruction characterization -/

private lemma part4 (R : CRingData) (KX KY KXY : ModData R) (T : TensorProd KX KY)
    (extProd : BilinMap KX KY KXY) (Φ : ModHom KXY T.toMod)
    (hleft : ∀ t : T.toMod.Carrier, Φ.toFun ((kunnethMap T extProd).toFun t) = t) :
    (∀ α : KXY.Carrier, ∃ t : T.toMod.Carrier, (kunnethMap T extProd).toFun t = α) ↔
    (∀ α : KXY.Carrier, Φ.toFun α = T.toMod.zero → α = KXY.zero) := by
  constructor
  · intro hsurj α hΦα
    rcases hsurj α with ⟨t, rfl⟩
    rw [hleft] at hΦα
    rw [hΦα, (kunnethMap T extProd).map_zero]
  · intro hker α
    let t := Φ.toFun α
    let β := KXY.add α (KXY.neg ((kunnethMap T extProd).toFun t))
    have hΦβ : Φ.toFun β = T.toMod.zero := by
      dsimp only [β]
      rw [Φ.map_add, mod_hom_map_neg, hleft, T.toMod.add_neg]
    have hβ0 : β = KXY.zero := hker β hΦβ
    refine ⟨t, ?_⟩
    have h1 := congrArg (fun z => KXY.add z ((kunnethMap T extProd).toFun t)) hβ0
    dsimp only [β] at h1
    rw [KXY.add_assoc, mod_neg_add, KXY.add_zero, KXY.zero_add] at h1
    exact h1.symm

theorem OMA.solution : type_of% @OMA.S_mo_444166.main :=
  ⟨part1, part2, part3, part4⟩
