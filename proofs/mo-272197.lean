import OMAStatements.S_mo_272197
import Mathlib.Init

namespace OMA.S_mo_272197

/-! ### Part 1: Closed Subspaces and Emerton Prop. 2.1.23 -/

private lemma lc_neg_add {K : FieldData} (V : LCKSpace K) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  have h : V.add (V.add x y) (V.neg (V.add x y)) =
      V.add (V.add x y) (V.add (V.neg x) (V.neg y)) := by
    rw [V.add_comm (V.add x y) (V.neg (V.add x y)), V.add_left_neg,
      V.add_assoc, ← V.add_assoc y, V.add_comm y (V.neg x), V.add_assoc (V.neg x),
      V.add_comm y (V.neg y), V.add_left_neg, V.add_zero, V.add_comm x (V.neg x), V.add_left_neg]
  have h1 := congrArg (V.add (V.neg (V.add x y))) h
  rw [← V.add_assoc (V.neg (V.add x y)) (V.add x y),
    ← V.add_assoc (V.neg (V.add x y)) (V.add x y),
    V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private lemma lc_neg_neg {K : FieldData} (V : LCKSpace K) (x : V.Carrier) :
    V.neg (V.neg x) = x := by
  have h : V.add (V.neg x) (V.neg (V.neg x)) = V.add (V.neg x) x := by
    rw [V.add_comm (V.neg x) (V.neg (V.neg x)), V.add_left_neg, V.add_left_neg]
  have h1 := congrArg (V.add x) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_comm x (V.neg x), V.add_left_neg,
    V.zero_add, V.zero_add] at h1
  exact h1

private lemma evalLinComb_mem {K : FieldData} {G : GroupData} {V : LCKSpace K}
    {A : LCAction G V} (W : ClosedGSubspace A)
    (ops : List (K.Carrier × G.Carrier)) (f : G.Carrier → V.Carrier)
    (hf : TakesValuesIn W f) :
    W.mem (evalLinComb V ops f) := by
  induction ops with
  | nil => exact W.zero_mem
  | cons hd rest ih =>
    rcases hd with ⟨c, g⟩
    exact W.add_mem _ _ (W.smul_mem c _ (hf g)) ih

private lemma evalLinComb_subspace {K : FieldData} {G : GroupData} {V : LCKSpace K}
    {A : LCAction G V} (W : ClosedGSubspace A)
    (ops : List (K.Carrier × G.Carrier))
    (h : G.Carrier → (subspaceLC W).Carrier) (f : G.Carrier → V.Carrier)
    (hval : ∀ g, (h g).val = f g) :
    (evalLinComb (subspaceLC W) ops h).val = evalLinComb V ops f := by
  induction ops with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨c, g⟩
    change V.add (V.smul c (h g).val) (evalLinComb (subspaceLC W) rest h).val =
      V.add (V.smul c (f g)) (evalLinComb V rest f)
    rw [hval g, ih]

private lemma partialSum_subspace {K : FieldData} {G : GroupData}
    (S : CoeffApproxScheme G K) {V : LCKSpace K} {A : LCAction G V}
    (W : ClosedGSubspace A) (cW : Nat → (subspaceLC W).Carrier) (g : G.Carrier) :
    ∀ n : Nat, (partialSum S (subspaceLC W) cW g n).val =
      partialSum S V (fun k => (cW k).val) g n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change V.add (partialSum S (subspaceLC W) cW g n).val (V.smul (S.basis n g) (cW n).val) =
      V.add (partialSum S V (fun k => (cW k).val) g n) (V.smul (S.basis n g) (cW n).val)
    rw [ih]

private lemma closed_tendsto {K : FieldData} {G : GroupData} {V : LCKSpace K}
    {A : LCAction G V} (W : ClosedGSubspace A)
    (seq : Nat → V.Carrier) (lim : V.Carrier)
    (hmem : ∀ m, W.mem (seq m)) (ht : Tendsto V seq lim) :
    W.mem lim := by
  apply W.is_closed lim
  intro α
  obtain ⟨N, hN⟩ := ht α
  refine ⟨seq N, hmem N, ?_⟩
  have h1 := V.nbhd_neg α _ (hN N (Nat.le_refl N))
  rw [lc_neg_add, lc_neg_neg, V.add_comm] at h1
  exact h1

private lemma part1 (K : FieldData) (G : GroupData) (S : CoeffApproxScheme G K)
    (V : LCKSpace K) (A : LCAction G V) (W : ClosedGSubspace A)
    (f : G.Carrier → V.Carrier) :
    (TakesValuesIn W f ∧ IsGAnalytic S V f) ↔
      (∃ h : G.Carrier → (subspaceLC W).Carrier,
        (∀ g, (h g).val = f g) ∧ IsGAnalytic S (subspaceLC W) h) := by
  constructor
  · rintro ⟨hfW, ⟨c, hc0, hsum, happrox⟩⟩
    have hcW : ∀ n, W.mem (c n) := fun n =>
      closed_tendsto W (fun m => evalLinComb V (S.approxOps n m) f) (c n)
        (fun m => evalLinComb_mem W (S.approxOps n m) f hfW) (happrox n)
    let h : G.Carrier → (subspaceLC W).Carrier := fun g => ⟨f g, hfW g⟩
    let cW : Nat → (subspaceLC W).Carrier := fun k => ⟨c k, hcW k⟩
    refine ⟨h, fun _ => rfl, ⟨cW, hc0, ?_, ?_⟩⟩
    · intro g α
      let α' : V.Idx := α
      obtain ⟨N, hN⟩ := hsum g α'
      refine ⟨N, fun n hn => ?_⟩
      change V.inNbhd α' (V.add (partialSum S (subspaceLC W) cW g n).val (V.neg (f g)))
      rw [partialSum_subspace]
      exact hN n hn
    · intro n α
      obtain ⟨N, hN⟩ := happrox n α
      refine ⟨N, fun m hm => ?_⟩
      change V.inNbhd α (V.add (evalLinComb (subspaceLC W) (S.approxOps n m) h).val (V.neg (c n)))
      rw [evalLinComb_subspace W _ h f (fun _ => rfl)]
      exact hN m hm
  · rintro ⟨h, hval, ⟨cW, hc0, hsum, happrox⟩⟩
    refine ⟨fun g => hval g ▸ (h g).property, ⟨fun n => (cW n).val, hc0, ?_, ?_⟩⟩
    · intro g α
      obtain ⟨N, hN⟩ := hsum g α
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      change V.inNbhd α (V.add (partialSum S (subspaceLC W) cW g n).val (V.neg (h g).val)) at h1
      rw [partialSum_subspace, hval g] at h1
      exact h1
    · intro n α
      obtain ⟨N, hN⟩ := happrox n α
      refine ⟨N, fun m hm => ?_⟩
      have h1 := hN m hm
      change V.inNbhd α (V.add (evalLinComb (subspaceLC W) (S.approxOps n m) h).val (V.neg (cW n).val)) at h1
      rw [evalLinComb_subspace W _ h f hval] at h1
      exact h1

/-! ### Part 2: Orbit Injections & Continuous Bijection `W_{G-an} ≃ W_1` -/

private lemma part2 (K : FieldData) (G : GroupData) (S : CoeffApproxScheme G K)
    (V : LCKSpace K) (A : LCAction G V) (W : ClosedGSubspace A) :
    (∀ x y : AnalyticVectors S A, orbitEmbed S A x = orbitEmbed S A y → x = y) ∧
    (∀ x y : AnalyticVectors S (subspaceAction W),
      orbitEmbed S (subspaceAction W) x = orbitEmbed S (subspaceAction W) y → x = y) ∧
    (∀ x y : AnalyticVectors S A, natMap x = natMap y → x = y) ∧
    (∃ φ : AnalyticVectors S (subspaceAction W) → W1 S W,
      (∀ w, (φ w).val.val = w.val.val) ∧
      (∀ w₁ w₂, φ w₁ = φ w₂ → w₁ = w₂) ∧
      (∀ y : W1 S W, ∃ w, φ w = y) ∧
      (∀ α : V.Idx, ∀ w : AnalyticVectors S (subspaceAction W),
        AnalyticNbhd S (subspaceAction W) α w ↔ AnalyticNbhd S A α (φ w).val)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    have h1 := congrFun (congrArg Subtype.val h) G.one
    dsimp only [orbitEmbed, orbitMap] at h1
    rw [A.act_one, A.act_one] at h1
    exact Subtype.ext h1
  · intro x y h
    have h1 := congrFun (congrArg Subtype.val h) G.one
    dsimp only [orbitEmbed, orbitMap] at h1
    rw [(subspaceAction W).act_one, (subspaceAction W).act_one] at h1
    exact Subtype.ext h1
  · intro x y h
    exact Subtype.ext h
  · let φ : AnalyticVectors S (subspaceAction W) → W1 S W := fun w =>
      ⟨⟨w.val.val, ((part1 K G S V A W (orbitMap A w.val.val)).mpr
        ⟨orbitMap (subspaceAction W) w.val, fun _ => rfl, w.property⟩).2⟩, w.val.property⟩
    refine ⟨φ, fun _ => rfl, ?_, ?_, ?_⟩
    · intro w1 w2 h
      have h1 : w1.val.val = w2.val.val := congrArg (fun z => z.val.val) h
      exact Subtype.ext (Subtype.ext h1)
    · intro y
      have hW : TakesValuesIn W (orbitMap A y.val.val) := fun g => W.g_inv g y.val.val y.property
      obtain ⟨h, hval, hgan⟩ := (part1 K G S V A W (orbitMap A y.val.val)).mp ⟨hW, y.val.property⟩
      have heq : h = orbitMap (subspaceAction W) ⟨y.val.val, y.property⟩ :=
        funext fun g => Subtype.ext (hval g)
      rw [heq] at hgan
      refine ⟨⟨⟨y.val.val, y.property⟩, hgan⟩, ?_⟩
      exact Subtype.ext (Subtype.ext rfl)
    · intro α w
      constructor
      · intro hw c hc n
        have hW : TakesValuesIn W (orbitMap A w.val.val) := fun g => W.g_inv g w.val.val w.val.property
        have hcW : ∀ k, W.mem (c k) := fun k =>
          closed_tendsto W (fun m => evalLinComb V (S.approxOps k m) (orbitMap A w.val.val)) (c k)
            (fun m => evalLinComb_mem W (S.approxOps k m) (orbitMap A w.val.val) hW) (hc k)
        exact hw (fun k => ⟨c k, hcW k⟩) (fun k β => by
          obtain ⟨N, hN⟩ := hc k β
          refine ⟨N, fun m hm => ?_⟩
          change V.inNbhd β (V.add (evalLinComb (subspaceLC W) (S.approxOps k m) (orbitMap (subspaceAction W) w.val)).val (V.neg (c k)))
          rw [evalLinComb_subspace W _ (orbitMap (subspaceAction W) w.val) (orbitMap A w.val.val) (fun _ => rfl)]
          exact hN m hm) n
      · intro hφ cW hcW n
        exact hφ (fun k => (cW k).val) (fun k β => by
          obtain ⟨N, hN⟩ := hcW k β
          refine ⟨N, fun m hm => ?_⟩
          have h1 := hN m hm
          change V.inNbhd β (V.add (evalLinComb (subspaceLC W) (S.approxOps k m) (orbitMap (subspaceAction W) w.val)).val (V.neg (cW k).val)) at h1
          rw [evalLinComb_subspace W _ (orbitMap (subspaceAction W) w.val) (orbitMap A w.val.val) (fun _ => rfl)] at h1
          exact h1) n

/-! ### Part 3: Concrete 2-Adic Mahler Realization -/

private def signInt (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

private lemma signInt_succ (k : Nat) : signInt (k + 1) = - signInt k := by
  dsimp only [signInt]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

private def altChooseSum (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => signInt (n - k) * natChoose n k + altChooseSum n k

private def altMulChooseSum (n : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => signInt (n - k) * natChoose n k * (k : Int) + altMulChooseSum n k

private lemma natChoose_gt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      dsimp only [natChoose]
      rw [ih (by omega), ih (by omega)]
      rfl

private lemma natChoose_zero (n : Nat) : natChoose n 0 = 1 := by
  cases n <;> rfl

private lemma altChooseSum_succ (n : Nat) :
    ∀ m : Nat, m ≤ n + 1 →
      altChooseSum (n + 1) (m + 1) =
      signInt (n + 1 - m) * natChoose n m := by
  intro m hm
  induction m with
  | zero =>
    dsimp only [altChooseSum]
    rw [natChoose_zero, natChoose_zero, Int.mul_one, Int.add_zero]
  | succ m ih =>
    have hstep := ih (by omega)
    dsimp only [altChooseSum] at hstep ⊢
    rw [hstep, natChoose]
    have hsub : n + 1 - m = (n + 1 - (m + 1)) + 1 := by omega
    rw [hsub, signInt_succ, Int.mul_add, Int.neg_mul]
    omega

private lemma altChooseSum_zero (n : Nat) (hn : 1 ≤ n) :
    altChooseSum n (n + 1) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [altChooseSum_succ n (n + 1) (Nat.le_refl _), natChoose_gt (by omega), Int.mul_zero]

private lemma natChoose_one (n : Nat) : natChoose n 1 = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natChoose, ih, natChoose_zero]
    omega

private lemma mul_natChoose_eq (n k : Nat) :
    (k + 1 : Int) * natChoose (n + 1) (k + 1) = (n + 1 : Int) * natChoose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      rw [natChoose_gt (by omega), natChoose_gt (by omega), Int.mul_zero, Int.mul_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [natChoose_one (n + 2)]
      dsimp only [natChoose]
      omega
    | succ k =>
      have h1 : ((k + 1 : Int) + 1) * natChoose (n + 1) (k + 2) = (n + 1 : Int) * natChoose n (k + 1) := by
        simpa [Int.natCast_add] using ih (k + 1)
      have h2 := ih k
      change ((k + 1 : Int) + 1) * (natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 2)) =
        ((n + 1 : Int) + 1) * (natChoose n k + natChoose n (k + 1))
      rw [Int.mul_add, Int.mul_add, Int.add_mul (k + 1 : Int) 1 (natChoose (n + 1) (k + 1)),
        Int.one_mul, Int.add_mul (n + 1 : Int) 1 (natChoose n (k + 1)), Int.one_mul,
        Int.add_mul (n + 1 : Int) 1 (natChoose n k), Int.one_mul]
      have h5 : natChoose (n + 1) (k + 1) = natChoose n k + natChoose n (k + 1) := rfl
      omega

private lemma altMulChooseSum_eq (n : Nat) :
    ∀ m : Nat, altMulChooseSum (n + 1) (m + 1) = (n + 1 : Int) * altChooseSum n m := by
  intro m
  induction m with
  | zero =>
    dsimp only [altMulChooseSum, altChooseSum]
    omega
  | succ m ih =>
    rw [altMulChooseSum, ih, altChooseSum, Int.mul_add]
    have hsub : n + 1 - (m + 1) = n - m := by omega
    rw [hsub]
    have hmul := mul_natChoose_eq n m
    have h1 : signInt (n - m) * natChoose (n + 1) (m + 1) * ((m + 1 : Nat) : Int) =
        signInt (n - m) * (((m + 1 : Nat) : Int) * natChoose (n + 1) (m + 1)) := by
      rw [Int.mul_assoc, Int.mul_comm (natChoose (n + 1) (m + 1))]
    rw [h1, Int.natCast_add, Int.natCast_one, hmul]
    rw [← Int.mul_assoc, Int.mul_comm (signInt (n - m)) ((n : Int) + 1), Int.mul_assoc]

private lemma altMulChooseSum_zero (n : Nat) (hn : 2 ≤ n) :
    altMulChooseSum n (n + 1) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [altMulChooseSum_eq n (n + 1), altChooseSum_zero n (by omega), Int.mul_zero]

private lemma evalLinComb_mahlerDiffAux (n : Nat) (v : q2Space.Carrier) :
    ∀ m : Nat,
      evalLinComb (G := zGroup) q2Space (mahlerDiffAux n m) (orbitMap unipotentAction v) =
      ((altChooseSum n m : Rat) * v.1 + (altMulChooseSum n m : Rat) * (2 * v.2),
       (altChooseSum n m : Rat) * v.2) := by
  intro m
  induction m with
  | zero =>
    dsimp only [mahlerDiffAux, evalLinComb, altChooseSum, altMulChooseSum, q2Space]
    apply Prod.ext
    · change (0 : Rat) = 0 * v.1 + 0 * (2 * v.2); rw [Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
    · change (0 : Rat) = 0 * v.2; rw [Rat.zero_mul]
  | succ m ih =>
    change q2Space.add (q2Space.smul (((signInt (n - m) * natChoose n m : Int) : Rat)) (orbitMap unipotentAction v (m : Int)))
        (evalLinComb (G := zGroup) q2Space (mahlerDiffAux n m) (orbitMap unipotentAction v)) =
      ((altChooseSum n (m + 1) : Rat) * v.1 + (altMulChooseSum n (m + 1) : Rat) * (2 * v.2),
       (altChooseSum n (m + 1) : Rat) * v.2)
    rw [ih]
    dsimp only [altChooseSum, altMulChooseSum]
    apply Prod.ext
    · change ((signInt (n - m) * natChoose n m : Int) : Rat) * (v.1 + ((2 * (m : Int) : Int) : Rat) * v.2) +
          ((altChooseSum n m : Rat) * v.1 + (altMulChooseSum n m : Rat) * (2 * v.2)) =
        (((signInt (n - m) * natChoose n m + altChooseSum n m : Int) : Rat) * v.1 +
          ((signInt (n - m) * natChoose n m * (m : Int) + altMulChooseSum n m : Int) : Rat) * (2 * v.2))
      rw [Rat.intCast_add, Rat.intCast_add, Rat.add_mul, Rat.add_mul, Rat.mul_add]
      have h2m : ((2 * (m : Int) : Int) : Rat) = (m : Rat) * 2 := by
        rw [Rat.intCast_mul, Rat.mul_comm]; rfl
      have hterm : ((signInt (n - m) * natChoose n m : Int) : Rat) * (((2 * (m : Int) : Int) : Rat) * v.2) =
          ((signInt (n - m) * natChoose n m * (m : Int) : Int) : Rat) * (2 * v.2) := by
        rw [h2m, Rat.intCast_mul (signInt (n - m) * natChoose n m) (m : Int),
          ← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc]
        rfl
      rw [hterm]
      rw [Rat.add_assoc, ← Rat.add_assoc (((signInt (n - m) * natChoose n m * (m : Int) : Int) : Rat) * (2 * v.2)),
        Rat.add_comm (((signInt (n - m) * natChoose n m * (m : Int) : Int) : Rat) * (2 * v.2)),
        Rat.add_assoc, ← Rat.add_assoc]
    · change ((signInt (n - m) * natChoose n m : Int) : Rat) * v.2 + (altChooseSum n m : Rat) * v.2 =
        ((signInt (n - m) * natChoose n m + altChooseSum n m : Int) : Rat) * v.2
      rw [Rat.intCast_add, Rat.add_mul]

private lemma rat_div_one (x : Rat) : x / 1 = x := by
  change x * (1 : Rat)⁻¹ = x
  have h1 : (1 : Rat)⁻¹ = 1 := by
    rw [← Rat.one_mul (1 : Rat)⁻¹, Rat.mul_inv_cancel 1 (by decide)]
  rw [h1, Rat.mul_one]

private lemma unipotent_isGAnalytic (v : q2Space.Carrier) :
    IsGAnalytic mahlerScheme q2Space (orbitMap unipotentAction v) := by
  let c : Nat → q2Space.Carrier := fun n =>
    match n with
    | 0 => v
    | 1 => (2 * v.2, 0)
    | _ + 2 => (0, 0)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro k
    refine ⟨2, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n => exact q2Space.nbhd_zero k
  · intro g k
    refine ⟨2, fun N hN => ?_⟩
    have hps : ∀ m : Nat, 2 ≤ m → partialSum mahlerScheme q2Space c g m = orbitMap unipotentAction v g := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => omega
        | succ m =>
          cases m with
          | zero =>
            let gi : Int := g
            let vx : Rat := v.1; let vy : Rat := v.2
            dsimp only [partialSum, mahlerScheme, mahlerBinom, fallingFact, ratFact, c,
              orbitMap, unipotentAction, q2Space]
            apply Prod.ext
            · change (0 + (1 / 1) * vx) + ((1 * ((gi : Rat) - 0)) / (1 * (1 : Rat))) * (2 * vy) =
                vx + ((2 * gi : Int) : Rat) * vy
              have hsub : (gi : Rat) - 0 = (gi : Rat) := by
                rw [Rat.sub_eq_add_neg]; exact Rat.add_zero _
              rw [hsub, rat_div_one, Rat.one_mul, Rat.one_mul (1 : Rat), rat_div_one, Rat.zero_add, Rat.one_mul]
              have h2g : ((2 * gi : Int) : Rat) * vy = (gi : Rat) * (2 * vy) := by
                rw [Rat.intCast_mul, Rat.mul_comm ((2 : Int) : Rat) (gi : Rat), Rat.mul_assoc]; rfl
              rw [h2g]
            · change (0 + (1 / 1) * vy) + ((1 * ((gi : Rat) - 0)) / (1 * (1 : Rat))) * 0 = vy
              rw [rat_div_one, Rat.zero_add, Rat.one_mul, Rat.mul_zero, Rat.add_zero]
          | succ m =>
            change q2Space.add (partialSum mahlerScheme q2Space c g (m + 2))
                (q2Space.smul (mahlerScheme.basis (m + 2) g) q2Space.zero) = orbitMap unipotentAction v g
            rw [ih (by omega), q2Space.smul_zero, q2Space.add_zero]
    rw [hps N hN, q2Space.add_comm, q2Space.add_left_neg]
    exact q2Space.nbhd_zero k
  · intro n k
    refine ⟨0, fun _ _ => ?_⟩
    have heval : evalLinComb (G := zGroup) q2Space (mahlerDiffList n) (orbitMap unipotentAction v) = c n := by
      dsimp only [mahlerDiffList]
      rw [evalLinComb_mahlerDiffAux n v (n + 1)]
      cases n with
      | zero =>
        change ((1 : Rat) * v.1 + (0 : Rat) * (2 * v.2), (1 : Rat) * v.2) = v
        apply Prod.ext
        · change 1 * v.1 + 0 * (2 * v.2) = v.1; rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero]
        · change 1 * v.2 = v.2; rw [Rat.one_mul]
      | succ n =>
        cases n with
        | zero =>
          change ((0 : Rat) * v.1 + (1 : Rat) * (2 * v.2), (0 : Rat) * v.2) = (2 * v.2, 0)
          apply Prod.ext
          · change 0 * v.1 + 1 * (2 * v.2) = 2 * v.2; rw [Rat.zero_mul, Rat.one_mul, Rat.zero_add]
          · change 0 * v.2 = 0; rw [Rat.zero_mul]
        | succ n =>
          rw [altChooseSum_zero (n + 2) (by omega), altMulChooseSum_zero (n + 2) (by omega)]
          change ((0 : Rat) * v.1 + (0 : Rat) * (2 * v.2), (0 : Rat) * v.2) = (0, 0)
          apply Prod.ext
          · change 0 * v.1 + 0 * (2 * v.2) = 0; rw [Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
          · change 0 * v.2 = 0; rw [Rat.zero_mul]
    change q2Space.inNbhd k (q2Space.add (evalLinComb (G := zGroup) q2Space (mahlerDiffList n) (orbitMap unipotentAction v)) (q2Space.neg (c n)))
    rw [heval, q2Space.add_comm, q2Space.add_left_neg]
    exact q2Space.nbhd_zero k

end OMA.S_mo_272197

theorem OMA.solution : type_of% @OMA.S_mo_272197.main := by
  refine ⟨OMA.S_mo_272197.part1, OMA.S_mo_272197.part2, rfl,
    fun h => OMA.S_mo_272197.ratField.one_ne_zero h,
    fun h => by
      have h1 : (0 : Rat) + ((2 * (1 : Int) : Int) : Rat) * 1 = 0 := congrArg Prod.fst h
      rw [Rat.zero_add, Rat.mul_one] at h1
      exact absurd (congrArg Rat.num h1) (by decide),
    OMA.S_mo_272197.unipotent_isGAnalytic, ?_, ?_⟩
  · have h0 : OMA.S_mo_272197.W1 OMA.S_mo_272197.mahlerScheme OMA.S_mo_272197.axisSubspace :=
      ⟨⟨(0, 0), OMA.S_mo_272197.unipotent_isGAnalytic (0, 0)⟩, rfl⟩
    obtain ⟨_, _, _, φ, _, _, hsurj, _⟩ :=
      OMA.S_mo_272197.part2 _ _ OMA.S_mo_272197.mahlerScheme _ _ OMA.S_mo_272197.axisSubspace
    obtain ⟨w, _⟩ := hsurj h0
    exact ⟨w⟩
  · exact ⟨⟨⟨(0, 0), OMA.S_mo_272197.unipotent_isGAnalytic (0, 0)⟩, rfl⟩⟩
