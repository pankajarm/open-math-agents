import OMAStatements.S_mo_356334

namespace OMA.S_mo_356334.Proof

open OMA.S_mo_356334

/-! ### Basic `AbGrp` and `GMod` helpers -/

private theorem ab_add_zero (M : AbGrp) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem ab_add_neg (M : AbGrp) (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.neg_add]

private theorem ab_neg_zero (M : AbGrp) : M.neg M.zero = M.zero := by
  have h := M.neg_add M.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (M : AbGrp) (x : M.Carrier) : M.neg (M.neg x) = x := by
  have h1 : M.add (M.neg (M.neg x)) (M.add (M.neg x) x) = M.neg (M.neg x) := by
    rw [M.neg_add, ab_add_zero]
  rw [← M.add_assoc, M.neg_add, M.zero_add] at h1
  exact h1.symm

private theorem ab_neg_add_dist (M : AbGrp) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h : M.add (M.add x y) (M.add (M.neg x) (M.neg y)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x),
        ab_add_neg, ab_add_zero, ab_add_neg]
  have h2 : M.add (M.neg (M.add x y)) (M.add (M.add x y) (M.add (M.neg x) (M.neg y))) =
      M.neg (M.add x y) := by
    rw [h, ab_add_zero]
  rw [← M.add_assoc, M.neg_add, M.zero_add] at h2
  exact h2.symm

private theorem ab_eq_of_add_neg_eq_zero (M : AbGrp) {x y : M.Carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 : M.add (M.add x (M.neg y)) y = y := by rw [h, M.zero_add]
  rw [M.add_assoc, M.neg_add, ab_add_zero] at h1
  exact h1

private theorem gmod_act_zero {G : Grp} (M : GMod G) (g : G.Carrier) :
    M.act g M.ab.zero = M.ab.zero := by
  have h := M.act_add g M.ab.zero M.ab.zero
  rw [M.ab.zero_add] at h
  have h2 := congrArg (fun u => M.ab.add u (M.ab.neg (M.act g M.ab.zero))) h
  rw [ab_add_neg, M.ab.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2.symm

private theorem gmod_act_neg {G : Grp} (M : GMod G) (g : G.Carrier) (x : M.ab.Carrier) :
    M.act g (M.ab.neg x) = M.ab.neg (M.act g x) := by
  have h : M.ab.add (M.act g (M.ab.neg x)) (M.act g x) = M.ab.zero := by
    rw [← M.act_add, M.ab.neg_add, gmod_act_zero]
  have h2 := congrArg (fun u => M.ab.add u (M.ab.neg (M.act g x))) h
  rw [M.ab.zero_add, M.ab.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2

private theorem gmod_act_nsmul {G : Grp} (M : GMod G) (g : G.Carrier) (k : Nat) (x : M.ab.Carrier) :
    M.act g (abNsmul M.ab k x) = abNsmul M.ab k (M.act g x) := by
  induction k with
  | zero => exact gmod_act_zero M g
  | succ k ih => simp only [abNsmul, M.act_add, ih]

private theorem gmod_act_zsmul {G : Grp} (M : GMod G) (g : G.Carrier) (k : Int) (x : M.ab.Carrier) :
    M.act g (abZsmul M.ab k x) = abZsmul M.ab k (M.act g x) := by
  cases k with
  | ofNat n => exact gmod_act_nsmul M g n x
  | negSucc n => simp only [abZsmul, gmod_act_neg, gmod_act_nsmul]

private theorem abNsmul_add (M : AbGrp) (k : Nat) (x y : M.Carrier) :
    abNsmul M k (M.add x y) = M.add (abNsmul M k x) (abNsmul M k y) := by
  induction k with
  | zero => simp [abNsmul, M.zero_add]
  | succ k ih =>
    simp only [abNsmul, ih]
    rw [M.add_assoc, ← M.add_assoc (abNsmul M k y), M.add_comm (abNsmul M k y) x,
        M.add_assoc x, ← M.add_assoc]

private theorem abNsmul_neg (M : AbGrp) (k : Nat) (x : M.Carrier) :
    abNsmul M k (M.neg x) = M.neg (abNsmul M k x) := by
  induction k with
  | zero => simp [abNsmul, ab_neg_zero]
  | succ k ih => simp only [abNsmul, ih, ab_neg_add_dist]

private theorem abNsmul_zero (M : AbGrp) (k : Nat) : abNsmul M k M.zero = M.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp [abNsmul, ih, M.zero_add]

private theorem abNsmul_add_left (M : AbGrp) (a b : Nat) (x : M.Carrier) :
    abNsmul M (a + b) x = M.add (abNsmul M a x) (abNsmul M b x) := by
  induction b with
  | zero => simp [abNsmul, ab_add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, abNsmul, ih, abNsmul, M.add_assoc]

private theorem abZsmul_sub_one (M : AbGrp) (lam : Int) (x : M.Carrier) :
    abZsmul M (lam - 1) x = M.add (abZsmul M lam x) (M.neg x) := by
  cases lam with
  | ofNat n =>
    cases n with
    | zero =>
      change M.neg (M.add M.zero x) = M.add M.zero (M.neg x)
      rw [M.zero_add, M.zero_add]
    | succ n =>
      have hsub : Int.ofNat (n + 1) - 1 = Int.ofNat n := Int.add_sub_cancel (Int.ofNat n) 1
      rw [hsub]
      simp only [abZsmul, abNsmul, M.add_assoc, ab_add_neg, ab_add_zero]
  | negSucc n =>
    have hsub : Int.negSucc n - 1 = Int.negSucc (n + 1) := by omega
    rw [hsub]
    simp only [abZsmul, abNsmul, ab_neg_add_dist]

private theorem cocycle_one {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier)
    (hc : IsCocycle M c) : c G.one = M.ab.zero := by
  have h := hc G.one G.one
  rw [G.one_mul, M.act_one] at h
  have h2 := congrArg (fun u => M.ab.add u (M.ab.neg (c G.one))) h
  rw [ab_add_neg, M.ab.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2.symm

private theorem quot_map_one {G Q : Grp} (π : GrpQuot G Q) : π.toFun G.one = Q.one := by
  have hm := π.map_mul G.one G.one
  rw [G.one_mul] at hm
  have hmul := congrArg (Q.mul (Q.inv (π.toFun G.one))) hm
  rw [Q.inv_mul, ← Q.mul_assoc, Q.inv_mul, Q.one_mul] at hmul
  exact hmul.symm

private theorem quot_map_inv {G Q : Grp} (π : GrpQuot G Q) (g : G.Carrier) :
    π.toFun (G.inv g) = Q.inv (π.toFun g) := by
  have h : Q.mul (π.toFun g) (π.toFun (G.inv g)) = Q.one := by
    rw [← π.map_mul, G.mul_inv, quot_map_one]
  have h2 := congrArg (Q.mul (Q.inv (π.toFun g))) h
  rw [← Q.mul_assoc, Q.inv_mul, Q.one_mul, Q.mul_one] at h2
  exact h2

/-! ### Part 1: Inflation-Restriction exactness at `H¹` -/

private theorem part1 (G Q : Grp) (π : GrpQuot G Q) (MQ : GMod Q) :
    (∀ c₁ c₂, IsCocycle MQ c₁ → IsCocycle MQ c₂ →
      CohomEq (inflateMod π MQ) (inflateCocycle π MQ c₁) (inflateCocycle π MQ c₂) →
      CohomEq MQ c₁ c₂) ∧
    (∀ c, IsCocycle (inflateMod π MQ) c →
      (VanishesOnKer π MQ c ↔
        ∃ cQ, IsCocycle MQ cQ ∧ c = inflateCocycle π MQ cQ)) := by
  constructor
  · intro c₁ c₂ _ _ ⟨m, hm⟩
    refine ⟨m, fun q => ?_⟩
    obtain ⟨g, rfl⟩ := π.surj q
    exact hm g
  · intro c hc
    constructor
    · intro hvan
      have hwd : ∀ g₁ g₂, π.toFun g₁ = π.toFun g₂ → c g₁ = c g₂ := by
        intro g₁ g₂ hpi
        let h := G.mul (G.inv g₂) g₁
        have hh : π.toFun h = Q.one := by
          simp only [h, π.map_mul, quot_map_inv, hpi, Q.inv_mul]
        have heq : g₁ = G.mul g₂ h := by
          simp only [h, ← G.mul_assoc, G.mul_inv, G.one_mul]
        rw [heq, hc g₂ h, hvan h hh]
        simp only [inflateMod]
        rw [gmod_act_zero]
        exact ab_add_zero MQ.ab (c g₂)
      let cQ : Q.Carrier → MQ.ab.Carrier := fun q => c (Classical.choose (π.surj q))
      have hinf : c = inflateCocycle π MQ cQ := by
        funext g
        exact hwd g (Classical.choose (π.surj (π.toFun g))) (Classical.choose_spec (π.surj (π.toFun g))).symm
      refine ⟨cQ, ?_, hinf⟩
      intro q₁ q₂
      obtain ⟨g₁, rfl⟩ := π.surj q₁
      obtain ⟨g₂, rfl⟩ := π.surj q₂
      have h1 : cQ (π.toFun g₁) = c g₁ := (congrFun hinf g₁).symm
      have h2 : cQ (π.toFun g₂) = c g₂ := (congrFun hinf g₂).symm
      have h12 : cQ (Q.mul (π.toFun g₁) (π.toFun g₂)) = c (G.mul g₁ g₂) := by
        rw [← π.map_mul]; exact (congrFun hinf (G.mul g₁ g₂)).symm
      rw [h1, h2, h12]
      exact hc g₁ g₂
    · rintro ⟨cQ, hcQ, rfl⟩ h hh
      simp only [inflateCocycle, hh]
      exact cocycle_one MQ cQ hcQ

/-! ### Part 2: Sah's Lemma -/

private theorem part2 (G : Grp) (M : GMod G) (z : G.Carrier) (lam : Int)
    (hcomm : ∀ g, G.mul z g = G.mul g z)
    (hact : ∀ x, M.act z x = abZsmul M.ab lam x)
    (c : G.Carrier → M.ab.Carrier) (hc : IsCocycle M c) :
    IsCoboundary M (mapZsmul M (lam - 1) c) := by
  refine ⟨c z, fun g => ?_⟩
  have h1 := hc z g
  have h2 := hc g z
  rw [hcomm g] at h1
  have heq : M.ab.add (c z) (M.act z (c g)) = M.ab.add (c g) (M.act g (c z)) := h1.symm.trans h2
  rw [hact (c g)] at heq
  simp only [mapZsmul, abZsmul_sub_one]
  -- From c z + lam·c g = c g + g·c z, deduce lam·c g - c g = g·c z - c z
  have hstep := congrArg (fun u => M.ab.add u (M.ab.add (M.ab.neg (c z)) (M.ab.neg (c g)))) heq
  have hL : M.ab.add (M.ab.add (c z) (abZsmul M.ab lam (c g)))
      (M.ab.add (M.ab.neg (c z)) (M.ab.neg (c g))) =
      M.ab.add (abZsmul M.ab lam (c g)) (M.ab.neg (c g)) := by
    rw [M.ab.add_comm (c z), M.ab.add_assoc, ← M.ab.add_assoc (c z), ab_add_neg, M.ab.zero_add]
  have hR : M.ab.add (M.ab.add (c g) (M.act g (c z)))
      (M.ab.add (M.ab.neg (c z)) (M.ab.neg (c g))) =
      M.ab.add (M.act g (c z)) (M.ab.neg (c z)) := by
    rw [M.ab.add_comm (c g), M.ab.add_assoc, M.ab.add_comm (M.ab.neg (c z)),
        ← M.ab.add_assoc (c g), ab_add_neg, M.ab.zero_add]
  rw [hL, hR] at hstep
  exact hstep

/-! ### Cohomology equivalence helpers -/

private theorem cohomEq_refl {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) :
    CohomEq M c c :=
  ⟨M.ab.zero, fun g => by simp [mapAdd, mapNeg, ab_add_neg, gmod_act_zero, ab_neg_zero, M.ab.zero_add]⟩

private theorem cohomEq_symm {G : Grp} {M : GMod G} {c₁ c₂ : G.Carrier → M.ab.Carrier}
    (h : CohomEq M c₁ c₂) : CohomEq M c₂ c₁ := by
  rcases h with ⟨m, hm⟩
  refine ⟨M.ab.neg m, fun g => ?_⟩
  have hg := hm g
  simp only [mapAdd, mapNeg] at hg ⊢
  have hneg := congrArg M.ab.neg hg
  rw [ab_neg_add_dist, ab_neg_neg, M.ab.add_comm] at hneg
  rw [ab_neg_add_dist, ab_neg_neg, ← gmod_act_neg] at hneg
  rw [ab_neg_neg]
  exact hneg

private theorem cohomEq_trans {G : Grp} {M : GMod G} {c₁ c₂ c₃ : G.Carrier → M.ab.Carrier}
    (h1 : CohomEq M c₁ c₂) (h2 : CohomEq M c₂ c₃) : CohomEq M c₁ c₃ := by
  rcases h1 with ⟨m₁, hm₁⟩
  rcases h2 with ⟨m₂, hm₂⟩
  refine ⟨M.ab.add m₁ m₂, fun g => ?_⟩
  have g1 := hm₁ g; have g2 := hm₂ g
  simp only [mapAdd, mapNeg] at g1 g2 ⊢
  have hsum : M.ab.add (M.ab.add (c₁ g) (M.ab.neg (c₂ g))) (M.ab.add (c₂ g) (M.ab.neg (c₃ g))) =
      M.ab.add (c₁ g) (M.ab.neg (c₃ g)) := by
    rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg (c₂ g)), M.ab.neg_add, M.ab.zero_add]
  rw [← hsum, g1, g2, M.act_add, ab_neg_add_dist]
  rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg m₁), M.ab.add_comm (M.ab.neg m₁) (M.act g m₂),
      M.ab.add_assoc (M.act g m₂), ← M.ab.add_assoc]

private theorem cohomEq_add {G : Grp} {M : GMod G} {a₁ a₂ b₁ b₂ : G.Carrier → M.ab.Carrier}
    (ha : CohomEq M a₁ a₂) (hb : CohomEq M b₁ b₂) :
    CohomEq M (mapAdd M a₁ b₁) (mapAdd M a₂ b₂) := by
  rcases ha with ⟨m₁, hm₁⟩
  rcases hb with ⟨m₂, hm₂⟩
  refine ⟨M.ab.add m₁ m₂, fun g => ?_⟩
  have g1 := hm₁ g; have g2 := hm₂ g
  simp only [mapAdd, mapNeg] at g1 g2 ⊢
  rw [ab_neg_add_dist, M.act_add, ab_neg_add_dist]
  have hL : M.ab.add (M.ab.add (a₁ g) (b₁ g)) (M.ab.add (M.ab.neg (a₂ g)) (M.ab.neg (b₂ g))) =
      M.ab.add (M.ab.add (a₁ g) (M.ab.neg (a₂ g))) (M.ab.add (b₁ g) (M.ab.neg (b₂ g))) := by
    rw [M.ab.add_assoc, ← M.ab.add_assoc (b₁ g), M.ab.add_comm (b₁ g) (M.ab.neg (a₂ g)),
        M.ab.add_assoc (M.ab.neg (a₂ g)), ← M.ab.add_assoc]
  have hR : M.ab.add (M.ab.add (M.act g m₁) (M.act g m₂)) (M.ab.add (M.ab.neg m₁) (M.ab.neg m₂)) =
      M.ab.add (M.ab.add (M.act g m₁) (M.ab.neg m₁)) (M.ab.add (M.act g m₂) (M.ab.neg m₂)) := by
    rw [M.ab.add_assoc, ← M.ab.add_assoc (M.act g m₂), M.ab.add_comm (M.act g m₂) (M.ab.neg m₁),
        M.ab.add_assoc (M.ab.neg m₁), ← M.ab.add_assoc]
  rw [hL, hR, g1, g2]

private theorem cohomEq_nsmul {G : Grp} {M : GMod G} (k : Nat) {c₁ c₂ : G.Carrier → M.ab.Carrier}
    (h : CohomEq M c₁ c₂) : CohomEq M (mapNsmul M k c₁) (mapNsmul M k c₂) := by
  rcases h with ⟨m, hm⟩
  refine ⟨abNsmul M.ab k m, fun g => ?_⟩
  simp only [mapAdd, mapNeg, mapNsmul]
  rw [← abNsmul_neg, ← abNsmul_add, gmod_act_nsmul, ← abNsmul_neg, ← abNsmul_add]
  exact congrArg (abNsmul M.ab k) (hm g)

private theorem cohomEq_zero_iff_isCoboundary {G : Grp} (M : GMod G) (c : G.Carrier → M.ab.Carrier) :
    CohomEq M c (fun _ => M.ab.zero) ↔ IsCoboundary M c := by
  have h : mapAdd M c (mapNeg M (fun _ => M.ab.zero)) = c := by
    funext g; simp [mapAdd, mapNeg, ab_neg_zero, ab_add_zero]
  simp only [CohomEq, h]

private theorem gmodHom_zero {G : Grp} {M N : GMod G} (φ : GModHom M N) :
    φ.toFun M.ab.zero = N.ab.zero := by
  have h := φ.map_add M.ab.zero M.ab.zero
  rw [M.ab.zero_add] at h
  have h2 := congrArg (fun u => N.ab.add u (N.ab.neg (φ.toFun M.ab.zero))) h
  rw [ab_add_neg, N.ab.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2.symm

private theorem gmodHom_neg {G : Grp} {M N : GMod G} (φ : GModHom M N) (x : M.ab.Carrier) :
    φ.toFun (M.ab.neg x) = N.ab.neg (φ.toFun x) := by
  have h : N.ab.add (φ.toFun (M.ab.neg x)) (φ.toFun x) = N.ab.zero := by
    rw [← φ.map_add, M.ab.neg_add, gmodHom_zero]
  have h2 := congrArg (fun u => N.ab.add u (N.ab.neg (φ.toFun x))) h
  rw [N.ab.zero_add, N.ab.add_assoc, ab_add_neg, ab_add_zero] at h2
  exact h2

private theorem gmodHom_cohomEq {G : Grp} {M N : GMod G} (φ : GModHom M N)
    {c₁ c₂ : G.Carrier → M.ab.Carrier} (h : CohomEq M c₁ c₂) :
    CohomEq N (fun g => φ.toFun (c₁ g)) (fun g => φ.toFun (c₂ g)) := by
  rcases h with ⟨m, hm⟩
  refine ⟨φ.toFun m, fun g => ?_⟩
  have hg := congrArg φ.toFun (hm g)
  simp only [mapAdd, mapNeg, φ.map_add, gmodHom_neg, φ.map_act] at hg ⊢
  exact hg

/-! ### `FGAb` arithmetic helpers -/

private theorem fgAdd_zero {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (x : FGAb r ds) : fgAdd hpos x (fgZero hpos) = x := by
  cases x with
  | mk f t =>
    simp only [fgAdd, fgZero]
    congr 1
    · funext i; omega
    · funext j; apply Fin.ext; simp only [Nat.add_zero]; exact Nat.mod_eq_of_lt (t j).isLt

private theorem fgAdd_comm {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (x y : FGAb r ds) : fgAdd hpos x y = fgAdd hpos y x := by
  simp only [fgAdd]
  congr 1
  · funext i; omega
  · funext j; apply Fin.ext; simp [Nat.add_comm]

private theorem fgAdd_assoc {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (x y z : FGAb r ds) : fgAdd hpos (fgAdd hpos x y) z = fgAdd hpos x (fgAdd hpos y z) := by
  simp only [fgAdd]
  congr 1
  · funext i; omega
  · funext j; apply Fin.ext; simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private theorem fgAdd_neg {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (x : FGAb r ds) : fgAdd hpos x (fgNeg hpos x) = fgZero hpos := by
  simp only [fgAdd, fgNeg, fgZero]
  congr 1
  · funext i; omega
  · funext j; apply Fin.ext
    have hlt := (x.2 j).isLt
    have hsum : (x.2 j).val + (ds.get j - (x.2 j).val) = ds.get j := by omega
    simp only [Nat.add_mod_mod, hsum, Nat.mod_self]

private theorem fgNsmul_zero {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (x : FGAb r ds) : fgNsmul hpos 0 x = fgZero hpos := by
  simp [fgNsmul, fgZero]

private theorem fgNsmul_one {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (x : FGAb r ds) : fgNsmul hpos 1 x = x := by
  cases x with
  | mk f t =>
    simp only [fgNsmul]
    congr 1
    · funext i; omega
    · funext j; apply Fin.ext; simp only [Nat.one_mul]; exact Nat.mod_eq_of_lt (t j).isLt

private theorem fgNsmul_succ {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (k : Nat) (x : FGAb r ds) :
    fgNsmul hpos (k + 1) x = fgAdd hpos (fgNsmul hpos k x) x := by
  simp only [fgNsmul, fgAdd]
  congr 1
  · funext i; simp [Int.add_mul]
  · funext j; apply Fin.ext
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_mod, Nat.mod_mod]

private theorem fgNsmul_mul {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (a b : Nat) (x : FGAb r ds) :
    fgNsmul hpos (a * b) x = fgNsmul hpos a (fgNsmul hpos b x) := by
  simp only [fgNsmul]
  congr 1
  · funext i; simp [Int.mul_assoc]
  · funext j; apply Fin.ext
    simp only [Nat.mul_mod, Nat.mod_mod, Nat.mul_assoc]

private theorem fgNsmul_add {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (k : Nat) (x y : FGAb r ds) :
    fgNsmul hpos k (fgAdd hpos x y) = fgAdd hpos (fgNsmul hpos k x) (fgNsmul hpos k y) := by
  simp only [fgNsmul, fgAdd]
  congr 1
  · funext i; simp [Int.mul_add]
  · funext j; apply Fin.ext
    simp only [Nat.mul_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_add]

private theorem fgNsmul_neg {r : Nat} {ds : List Nat} (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (k : Nat) (x : FGAb r ds) :
    fgNsmul hpos k (fgNeg hpos x) = fgNeg hpos (fgNsmul hpos k x) := by
  induction k with
  | zero =>
    rw [fgNsmul_zero, fgNsmul_zero]
    simp only [fgNeg, fgZero]
    apply Prod.ext
    · funext i; simp
    · funext j; apply Fin.ext; simp
  | succ k ih =>
    rw [fgNsmul_succ, fgNsmul_succ, ih]
    have h1 : fgAdd hpos (fgAdd hpos (fgNsmul hpos k x) x) (fgAdd hpos (fgNeg hpos (fgNsmul hpos k x)) (fgNeg hpos x)) =
        fgZero hpos := by
      rw [fgAdd_assoc, ← fgAdd_assoc hpos x, fgAdd_comm hpos x (fgNeg hpos (fgNsmul hpos k x)),
          fgAdd_assoc hpos (fgNeg hpos (fgNsmul hpos k x)), fgAdd_neg, fgAdd_zero, fgAdd_neg]
    have h2 : fgAdd hpos (fgNeg hpos (fgAdd hpos (fgNsmul hpos k x) x))
        (fgAdd hpos (fgAdd hpos (fgNsmul hpos k x) x) (fgAdd hpos (fgNeg hpos (fgNsmul hpos k x)) (fgNeg hpos x))) =
        fgNeg hpos (fgAdd hpos (fgNsmul hpos k x) x) := by
      rw [h1, fgAdd_zero]
    rw [← fgAdd_assoc, fgAdd_comm hpos (fgNeg hpos _), fgAdd_neg, fgAdd_comm hpos (fgZero hpos), fgAdd_zero] at h2
    exact h2

private theorem fgSubgroup_nsmul {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    (U : FGSubgroup r hpos) (k : Nat) {x : FGAb r ds} (hx : U.mem x) :
    U.mem (fgNsmul hpos k x) := by
  induction k with
  | zero => rw [fgNsmul_zero]; exact U.zero_mem
  | succ k ih => rw [fgNsmul_succ]; exact U.add_mem ih hx

private theorem kummer_nsmul {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π) (N k : Nat) (x : FGAb r ds) :
    CohomEq (inflateMod π (K.torsMod N))
      (K.kummer N (fgNsmul hpos k x))
      (mapNsmul (inflateMod π (K.torsMod N)) k (K.kummer N x)) := by
  induction k with
  | zero =>
    rw [fgNsmul_zero]
    exact K.kummer_zero N
  | succ k ih =>
    rw [fgNsmul_succ]
    refine cohomEq_trans (K.kummer_add N _ x) ?_
    exact cohomEq_add ih (cohomEq_refl _ _)

/-! ### Part 3: `H¹(G_k, V_ℓ) = 0` forces `r = 0` -/

private theorem part3 (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (ell : Nat) (hell : 2 ≤ ell)
    (Gk Gl : Grp) (π : GrpQuot Gk Gl) (K : KummerSystem r hpos ell Gk Gl π)
    (htors : ∀ seq, IsEllAdicElem hpos ell seq →
      ∃ e : Nat, ∀ N, IsCoboundary (inflateMod π (K.torsMod N))
        (mapNsmul (inflateMod π (K.torsMod N)) (ell ^ e) (K.kummer N (seq N)))) :
    r = 0 := by
  cases r with
  | zero => rfl
  | succ r' =>
    exfalso
    let x0 : FGAb (r' + 1) ds := (fun i => if i.val = 0 then 1 else 0, fun j => ⟨0, hpos j⟩)
    have hseq : IsEllAdicElem hpos ell (fun _ => x0) := fun N =>
      ⟨fgZero hpos, by rw [fgAdd_neg]; simp [fgNsmul, fgZero]⟩
    obtain ⟨e, he⟩ := htors (fun _ => x0) hseq
    have hcob := he (e + 1)
    have hcohom : CohomEq (inflateMod π (K.torsMod (e + 1)))
        (K.kummer (e + 1) (fgNsmul hpos (ell ^ e) x0)) (fun _ => (K.torsMod (e + 1)).ab.zero) :=
      cohomEq_trans (kummer_nsmul K (e + 1) (ell ^ e) x0)
        ((cohomEq_zero_iff_isCoboundary _ _).mpr hcob)
    obtain ⟨y, hy⟩ := (K.kummer_ker (e + 1) _).mp hcohom
    have h0 := congrFun (congrArg Prod.fst hy) ⟨0, Nat.zero_lt_succ r'⟩
    simp only [fgNsmul, x0, ite_true, Int.mul_one] at h0
    have hpow : ell ^ (e + 1) = ell ^ e * ell := Nat.pow_succ ell e
    rw [hpow] at h0
    have hpos_e : (0 : Int) < ((ell ^ e : Nat) : Int) :=
      Int.ofNat_lt.mpr (Nat.pow_pos (by omega))
    have h1 : ((ell ^ e : Nat) : Int) * 1 = ((ell ^ e : Nat) : Int) * ((ell : Int) * y.1 ⟨0, Nat.zero_lt_succ r'⟩) := by
      rw [Int.mul_one, ← Int.mul_assoc]; exact h0
    have h2 : (1 : Int) = (ell : Int) * y.1 ⟨0, Nat.zero_lt_succ r'⟩ :=
      Int.eq_of_mul_eq_mul_left (by omega) h1
    have h3 : (ell : Int) ∣ 1 := ⟨y.1 ⟨0, Nat.zero_lt_succ r'⟩, h2⟩
    have h4 : ell ∣ 1 := Int.ofNat_dvd.mp h3
    have h5 : ell ≤ 1 := Nat.le_of_dvd (by omega) h4
    omega

/-! ### Number-theoretic helpers (Bezout, coprimality, prime-power factorization) -/

private theorem gcd_dvd_left_nat (a b : Nat) : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
private theorem gcd_dvd_right_nat (a b : Nat) : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b

private theorem bezout_nat : ∀ n a b : Nat, a + b ≤ n → Nat.gcd a b = 1 →
    ∃ u v : Nat, u * a + 1 = v * b ∨ v * b + 1 = u * a := by
  intro n
  induction n with
  | zero =>
    intro a b hle hgcd
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp at hgcd
  | succ n ih =>
    intro a b hle hgcd
    by_cases ha : a = 0
    · subst ha
      simp at hgcd
      subst hgcd
      exact ⟨0, 1, Or.inl (by omega)⟩
    · by_cases hb : b = 0
      · subst hb
        simp at hgcd
        subst hgcd
        exact ⟨1, 0, Or.inr (by omega)⟩
      · by_cases hab : a ≤ b
        · have hsub : Nat.gcd a (b - a) = 1 := by
            rw [Nat.gcd_sub_self_right hab, hgcd]
          have hle' : a + (b - a) ≤ n := by omega
          rcases ih a (b - a) hle' hsub with ⟨u, v, h | h⟩
          · refine ⟨u + v, v, Or.inl ?_⟩
            have hmul : v * (b - a) + v * a = v * b := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hab]
            have : (u + v) * a + 1 = u * a + 1 + v * a := by
              rw [Nat.add_mul]; omega
            omega
          · refine ⟨u + v, v, Or.inr ?_⟩
            have hmul : v * (b - a) + v * a = v * b := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hab]
            have : (u + v) * a = u * a + v * a := Nat.add_mul u v a
            omega
        · have hba : b ≤ a := by omega
          have hsub : Nat.gcd (a - b) b = 1 := by
            rw [Nat.gcd_sub_self_left hba, hgcd]
          have hle' : (a - b) + b ≤ n := by omega
          rcases ih (a - b) b hle' hsub with ⟨u, v, h | h⟩
          · refine ⟨u, u + v, Or.inl ?_⟩
            have hmul : u * (a - b) + u * b = u * a := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hba]
            have : (u + v) * b = u * b + v * b := Nat.add_mul u v b
            omega
          · refine ⟨u, u + v, Or.inr ?_⟩
            have hmul : u * (a - b) + u * b = u * a := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hba]
            have : (u + v) * b + 1 = v * b + 1 + u * b := by
              rw [Nat.add_mul]; omega
            omega

private theorem gcd_one_mul_right {d a b : Nat} (ha : Nat.gcd d a = 1) (hb : Nat.gcd d b = 1) :
    Nat.gcd d (a * b) = 1 := by
  let g := Nat.gcd d (a * b)
  have hd : g ∣ d := Nat.gcd_dvd_left d (a * b)
  have hab : g ∣ a * b := Nat.gcd_dvd_right d (a * b)
  rcases hd with ⟨k1, hk1⟩
  rcases hab with ⟨k2, hk2⟩
  have hgb : g ∣ b := by
    rcases bezout_nat (d + a) d a (Nat.le_refl _) ha with ⟨u, v, h | h⟩
    · refine ⟨v * k2 - u * b * k1, ?_⟩
      have h1 : (u * d + 1) * b = (v * a) * b := congrArg (· * b) h
      have h2 : u * b * d + b = v * (a * b) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc v a b] at h1
        have h3 : u * d * b = u * b * d := Nat.mul_right_comm u d b
        rw [h3] at h1; exact h1
      have hA : v * (a * b) = g * (v * k2) := by
        rw [hk2]; simp [Nat.mul_left_comm]
      have hB : u * b * d = g * (u * b * k1) := by
        rw [hk1]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [Nat.mul_sub, ← hA, ← hB]; omega
    · refine ⟨u * b * k1 - v * k2, ?_⟩
      have h1 : (v * a + 1) * b = (u * d) * b := congrArg (· * b) h
      have h2 : v * (a * b) + b = u * b * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc v a b] at h1
        have h3 : u * d * b = u * b * d := Nat.mul_right_comm u d b
        rw [h3] at h1; exact h1
      have hA : v * (a * b) = g * (v * k2) := by
        rw [hk2]; simp [Nat.mul_left_comm]
      have hB : u * b * d = g * (u * b * k1) := by
        rw [hk1]; simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [Nat.mul_sub, ← hA, ← hB]; omega
  have hgd : g ∣ d := ⟨k1, hk1⟩
  have h1 : g ∣ Nat.gcd d b := Nat.dvd_gcd hgd hgb
  rw [hb] at h1
  exact Nat.dvd_one.mp h1

private theorem gcd_one_pow_right {d ell : Nat} (h : Nat.gcd d ell = 1) (k : Nat) :
    Nat.gcd d (ell ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_one_mul_right ih h

private theorem exists_ell_pow_mul_dvd (ell : Nat) (_hell : 2 ≤ ell) :
    ∀ M : Nat, 1 ≤ M → ∃ b d : Nat, M ∣ ell ^ b * d ∧ Nat.gcd d ell = 1 := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro hM
    by_cases hg : Nat.gcd M ell = 1
    · exact ⟨0, M, by simp, hg⟩
    · have hg_pos : 1 ≤ Nat.gcd M ell := Nat.gcd_pos_of_pos_left ell (by omega)
      have hg_gt1 : 2 ≤ Nat.gcd M ell := by omega
      rcases Nat.gcd_dvd_left M ell with ⟨M', hM'⟩
      rcases Nat.gcd_dvd_right M ell with ⟨q, hq⟩
      have hM'pos : 1 ≤ M' := by
        rcases M' with _ | M'
        · simp at hM'; omega
        · omega
      have hlt : M' < M := by
        have : 2 * M' ≤ Nat.gcd M ell * M' := Nat.mul_le_mul_right M' hg_gt1
        omega
      rcases ih M' hlt hM'pos with ⟨b, d, ⟨k, hk⟩, hgcd⟩
      refine ⟨b + 1, d, ⟨q * k, ?_⟩, hgcd⟩
      calc ell ^ (b + 1) * d = ell * (ell ^ b * d) := by
            rw [Nat.pow_succ]; simp [Nat.mul_comm, Nat.mul_left_comm]
        _ = ell * (M' * k) := by rw [hk]
        _ = (Nat.gcd M ell * q) * (M' * k) := congrArg (· * (M' * k)) hq
        _ = (Nat.gcd M ell * M') * (q * k) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
        _ = M * (q * k) := by rw [← hM']

private theorem fgMulSub_of_dvd {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {a b : Nat} (hdvd : a ∣ b) {x : FGAb r ds} (hx : fgMulSub hpos b x) :
    fgMulSub hpos a x := by
  rcases hdvd with ⟨k, rfl⟩
  rcases hx with ⟨y, rfl⟩
  exact ⟨fgNsmul hpos k y, fgNsmul_mul hpos a k y⟩

private theorem fgMulSub_cancel_coprime {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j} {d m : Nat}
    (hgcd : Nat.gcd d m = 1) {x : FGAb r ds} (hx : fgMulSub hpos m (fgNsmul hpos d x)) :
    fgMulSub hpos m x := by
  rcases hx with ⟨y, hy⟩
  rcases bezout_nat (d + m) d m (Nat.le_refl _) hgcd with ⟨u, v, h | h⟩
  · -- u * d + 1 = v * m => x = v * m * x - u * d * x = m * (v * x - u * y)
    refine ⟨fgAdd hpos (fgNsmul hpos v x) (fgNeg hpos (fgNsmul hpos u y)), ?_⟩
    rw [fgNsmul_add, fgNsmul_neg, ← fgNsmul_mul, ← fgNsmul_mul,
        Nat.mul_comm m v, Nat.mul_comm m u, fgNsmul_mul hpos u m y, ← hy,
        ← fgNsmul_mul, ← h, fgNsmul_succ, fgAdd_assoc, fgAdd_comm hpos x, ← fgAdd_assoc,
        fgAdd_neg, fgAdd_comm, fgAdd_zero]
  · -- v * m + 1 = u * d => x = u * d * x - v * m * x = m * (u * y - v * x)
    refine ⟨fgAdd hpos (fgNsmul hpos u y) (fgNeg hpos (fgNsmul hpos v x)), ?_⟩
    rw [fgNsmul_add, fgNsmul_neg, ← fgNsmul_mul, ← fgNsmul_mul,
        Nat.mul_comm m u, Nat.mul_comm m v, fgNsmul_mul hpos u m y, ← hy,
        ← fgNsmul_mul, ← h, fgNsmul_succ, fgAdd_assoc, fgAdd_comm hpos x, ← fgAdd_assoc,
        fgAdd_neg, fgAdd_comm, fgAdd_zero]

private theorem fgMulSub_mul_of_coprime {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j} {a b : Nat}
    (hgcd : Nat.gcd a b = 1) {x : FGAb r ds}
    (ha : fgMulSub hpos a x) (hb : fgMulSub hpos b x) :
    fgMulSub hpos (a * b) x := by
  rcases ha with ⟨y1, hy1⟩
  rcases hb with ⟨y2, hy2⟩
  rcases bezout_nat (a + b) a b (Nat.le_refl _) hgcd with ⟨u, v, h | h⟩
  · -- u * a + 1 = v * b => x = v * b * x - u * a * x = v * b * (a * y1) - u * a * (b * y2)
    refine ⟨fgAdd hpos (fgNsmul hpos v y1) (fgNeg hpos (fgNsmul hpos u y2)), ?_⟩
    rw [fgNsmul_add, fgNsmul_neg, ← fgNsmul_mul, ← fgNsmul_mul]
    have h1 : a * b * v = v * b * a := by simp [Nat.mul_comm, Nat.mul_left_comm]
    have h2 : a * b * u = u * a * b := by simp [Nat.mul_comm, Nat.mul_left_comm]
    rw [h1, h2, fgNsmul_mul hpos (v * b) a y1, fgNsmul_mul hpos (u * a) b y2, ← hy1, ← hy2,
        ← h, fgNsmul_succ, fgAdd_assoc, fgAdd_comm hpos x, ← fgAdd_assoc, fgAdd_neg,
        fgAdd_comm, fgAdd_zero]
  · -- v * b + 1 = u * a => x = u * a * x - v * b * x = u * a * (b * y2) - v * b * (a * y1)
    refine ⟨fgAdd hpos (fgNsmul hpos u y2) (fgNeg hpos (fgNsmul hpos v y1)), ?_⟩
    rw [fgNsmul_add, fgNsmul_neg, ← fgNsmul_mul, ← fgNsmul_mul]
    have h1 : a * b * u = u * a * b := by simp [Nat.mul_comm, Nat.mul_left_comm]
    have h2 : a * b * v = v * b * a := by simp [Nat.mul_comm, Nat.mul_left_comm]
    rw [h1, h2, fgNsmul_mul hpos (u * a) b y2, fgNsmul_mul hpos (v * b) a y1, ← hy2, ← hy1,
        ← h, fgNsmul_succ, fgAdd_assoc, fgAdd_comm hpos x, ← fgAdd_assoc, fgAdd_neg,
        fgAdd_comm, fgAdd_zero]

private theorem fgMulSub_add {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {m : Nat} {x y : FGAb r ds} (hx : fgMulSub hpos m x) (hy : fgMulSub hpos m y) :
    fgMulSub hpos m (fgAdd hpos x y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨fgAdd hpos a b, (fgNsmul_add hpos m a b).symm⟩

private theorem fgMulSub_neg {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {m : Nat} {x : FGAb r ds} (hx : fgMulSub hpos m x) :
    fgMulSub hpos m (fgNeg hpos x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨fgNeg hpos a, (fgNsmul_neg hpos m a).symm⟩

private theorem fgMulSub_nsmul {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {m : Nat} (k : Nat) {x : FGAb r ds} (hx : fgMulSub hpos m x) :
    fgMulSub hpos m (fgNsmul hpos k x) := by
  rcases hx with ⟨a, rfl⟩
  refine ⟨fgNsmul hpos k a, ?_⟩
  rw [← fgNsmul_mul, ← fgNsmul_mul, Nat.mul_comm]

private theorem fgAdd_neg_eq_zero_imp {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j} {x y : FGAb r ds}
    (h : fgAdd hpos x (fgNeg hpos y) = fgZero hpos) : x = y := by
  have h1 := congrArg (fun u => fgAdd hpos u y) h
  rw [fgAdd_assoc, fgAdd_comm hpos (fgNeg hpos y) y, fgAdd_neg, fgAdd_zero,
      fgAdd_comm hpos (fgZero hpos) y, fgAdd_zero] at h1
  exact h1

private theorem fgAdd_cancel_middle {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j} (x y z : FGAb r ds) :
    fgAdd hpos (fgAdd hpos x (fgNeg hpos y)) (fgAdd hpos y (fgNeg hpos z)) =
      fgAdd hpos x (fgNeg hpos z) := by
  rw [fgAdd_assoc, ← fgAdd_assoc hpos (fgNeg hpos y) y, fgAdd_comm hpos (fgNeg hpos y) y,
      fgAdd_neg, fgAdd_comm hpos (fgZero hpos), fgAdd_zero]

/-! ### Part 4: Tate-Serre ℓ-primary congruence theorem -/

private theorem inCongLevel_iff_exists_gl {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π) (N : Nat) (x : FGAb r ds) :
    InCongLevel K N x ↔
      ∃ f : Gl.Carrier → (K.torsMod N).ab.Carrier,
        IsCocycle (K.torsMod N) f ∧
        CohomEq (inflateMod π (K.torsMod N)) (K.kummer N x) (inflateCocycle π (K.torsMod N) f) := by
  constructor
  · rintro ⟨c, hc, hvan, hcoh⟩
    rcases (part1 Gk Gl π (K.torsMod N)).2 c hc |>.mp hvan with ⟨f, hf, rfl⟩
    exact ⟨f, hf, hcoh⟩
  · rintro ⟨f, hf, hcoh⟩
    refine ⟨inflateCocycle π (K.torsMod N) f, ?_, ?_, hcoh⟩
    · intro g₁ g₂
      simp only [inflateCocycle, inflateMod, π.map_mul]
      exact hf (π.toFun g₁) (π.toFun g₂)
    · exact ((part1 Gk Gl π (K.torsMod N)).2 _ (by
        intro g₁ g₂; simp only [inflateCocycle, inflateMod, π.map_mul]
        exact hf (π.toFun g₁) (π.toFun g₂))).mpr ⟨f, hf, rfl⟩

private theorem inCongLevel_step_down {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π) {N : Nat} {x : FGAb r ds}
    (h : InCongLevel K (N + 1) x) : InCongLevel K N x := by
  rw [inCongLevel_iff_exists_gl] at h ⊢
  rcases h with ⟨f, hf, hcoh⟩
  refine ⟨fun q => (K.proj N).toFun (f q), ?_, ?_⟩
  · intro q₁ q₂
    dsimp only
    rw [hf q₁ q₂, (K.proj N).map_add, (K.proj N).map_act]
  · have hproj : CohomEq (inflateMod π (K.torsMod N))
        (fun g => (K.proj N).toFun (K.kummer (N + 1) x g))
        (inflateCocycle π (K.torsMod N) (fun q => (K.proj N).toFun (f q))) := by
      let φ : GModHom (inflateMod π (K.torsMod (N + 1))) (inflateMod π (K.torsMod N)) := {
        toFun := (K.proj N).toFun
        map_add := (K.proj N).map_add
        map_act := fun g m => (K.proj N).map_act (π.toFun g) m
      }
      exact gmodHom_cohomEq φ hcoh
    exact cohomEq_trans (cohomEq_symm (K.kummer_compat N x)) hproj

private theorem inCongLevel_le {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π) {N M : Nat} (hle : M ≤ N) {x : FGAb r ds}
    (h : InCongLevel K N x) : InCongLevel K M x := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih (inCongLevel_step_down K h)

private theorem inCongLevel_nsmul {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π) (N k : Nat) {x : FGAb r ds}
    (h : InCongLevel K N x) : InCongLevel K N (fgNsmul hpos k x) := by
  rw [inCongLevel_iff_exists_gl] at h ⊢
  rcases h with ⟨f, hf, hcoh⟩
  refine ⟨mapNsmul (K.torsMod N) k f, ?_, ?_⟩
  · intro q₁ q₂
    simp only [mapNsmul]
    rw [hf q₁ q₂, abNsmul_add, gmod_act_nsmul]
  · have h1 := kummer_nsmul K N k x
    have h2 := cohomEq_nsmul k hcoh
    exact cohomEq_trans h1 h2

private theorem inCongLevel_of_mod_eq {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π) (N : Nat) {x y : FGAb r ds}
    (hx : InCongLevel K N x)
    (hdiff : fgMulSub hpos (ell ^ N) (fgAdd hpos y (fgNeg hpos x))) :
    InCongLevel K N y := by
  rw [inCongLevel_iff_exists_gl] at hx ⊢
  rcases hx with ⟨f, hf, hcoh⟩
  refine ⟨f, hf, ?_⟩
  have hkd : CohomEq (inflateMod π (K.torsMod N))
      (K.kummer N (fgAdd hpos y (fgNeg hpos x))) (fun _ => (K.torsMod N).ab.zero) :=
    (K.kummer_ker N _).mpr hdiff
  have hy_eq : y = fgAdd hpos (fgAdd hpos y (fgNeg hpos x)) x := by
    rw [fgAdd_assoc, fgAdd_comm hpos (fgNeg hpos x) x, fgAdd_neg, fgAdd_zero]
  have hky : CohomEq (inflateMod π (K.torsMod N)) (K.kummer N y) (K.kummer N x) := by
    have h1 : CohomEq (inflateMod π (K.torsMod N)) (K.kummer N y)
        (mapAdd (inflateMod π (K.torsMod N))
          (K.kummer N (fgAdd hpos y (fgNeg hpos x))) (K.kummer N x)) := by
      have h := K.kummer_add N (fgAdd hpos y (fgNeg hpos x)) x
      rw [← hy_eq] at h
      exact h
    have h2 : CohomEq (inflateMod π (K.torsMod N))
        (mapAdd (inflateMod π (K.torsMod N))
          (K.kummer N (fgAdd hpos y (fgNeg hpos x))) (K.kummer N x))
        (mapAdd (inflateMod π (K.torsMod N)) (fun _ => (K.torsMod N).ab.zero) (K.kummer N x)) :=
      cohomEq_add hkd (cohomEq_refl _ _)
    have h3 : mapAdd (inflateMod π (K.torsMod N)) (fun _ => (K.torsMod N).ab.zero) (K.kummer N x) =
        K.kummer N x := by
      funext g; simp [mapAdd, inflateMod, (K.torsMod N).ab.zero_add]
    rw [h3] at h2
    exact cohomEq_trans h1 h2
  exact cohomEq_trans hky hcoh

/-- Core effective step: if `K.kummer (m + b + c) x` is cohomologous to an inflated `G_ℓ`-cocycle
    whose `ℓ^c`-multiple is a coboundary, and `Ctors` contains `ℓ^b d M` and has no nontrivial
    `ℓ`-torsion, then `x ∈ ℓ^m M`. -/
private theorem part4_core_step {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π)
    (Ctors : FGSubgroup r hpos)
    (htors : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    {c b d m : Nat} (hgcd : Nat.gcd d ell = 1)
    (hCtors : ∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x)
    {x : FGAb r ds}
    (hx_ctors : Ctors.mem x)
    (f : Gl.Carrier → (K.torsMod (m + b + c)).ab.Carrier)
    (hcoh : CohomEq (inflateMod π (K.torsMod (m + b + c)))
      (K.kummer (m + b + c) x) (inflateCocycle π (K.torsMod (m + b + c)) f))
    (hkill : IsCoboundary (K.torsMod (m + b + c)) (mapNsmul (K.torsMod (m + b + c)) (ell ^ c) f)) :
    fgMulSub hpos (ell ^ m) x := by
  have hkill_inf : CohomEq (inflateMod π (K.torsMod (m + b + c)))
      (mapNsmul (inflateMod π (K.torsMod (m + b + c))) (ell ^ c)
        (inflateCocycle π (K.torsMod (m + b + c)) f))
      (fun _ => (K.torsMod (m + b + c)).ab.zero) := by
    apply (cohomEq_zero_iff_isCoboundary (inflateMod π (K.torsMod (m + b + c))) _).mpr
    rcases hkill with ⟨m0, hm0⟩
    refine ⟨m0, fun g => ?_⟩
    exact hm0 (π.toFun g)
  have hk_mul : CohomEq (inflateMod π (K.torsMod (m + b + c)))
      (K.kummer (m + b + c) (fgNsmul hpos (ell ^ c) x))
      (fun _ => (K.torsMod (m + b + c)).ab.zero) :=
    cohomEq_trans (kummer_nsmul K (m + b + c) (ell ^ c) x)
      (cohomEq_trans (cohomEq_nsmul (ell ^ c) hcoh) hkill_inf)
  have hdiv : fgMulSub hpos (ell ^ (m + b + c)) (fgNsmul hpos (ell ^ c) x) :=
    (K.kummer_ker (m + b + c) _).mp hk_mul
  rcases hdiv with ⟨y, hy⟩
  let z := fgAdd hpos x (fgNeg hpos (fgNsmul hpos (ell ^ (m + b)) y))
  have hz_tors : fgNsmul hpos (ell ^ c) z = fgZero hpos := by
    simp only [z, fgNsmul_add, fgNsmul_neg, ← fgNsmul_mul]
    have hpow : ell ^ c * ell ^ (m + b) = ell ^ (m + b + c) := by
      rw [Nat.mul_comm, ← Nat.pow_add]
    rw [hpow, ← hy, fgAdd_neg]
  have hdz_tors : IsEllTors hpos ell (fgNsmul hpos d z) := by
    refine ⟨c, ?_⟩
    rw [← fgNsmul_mul, Nat.mul_comm, fgNsmul_mul, hz_tors]
    simp [fgNsmul, fgZero]
  have hdz_ctors : Ctors.mem (fgNsmul hpos d z) := by
    simp only [z, fgNsmul_add, fgNsmul_neg]
    refine Ctors.add_mem (fgSubgroup_nsmul Ctors d hx_ctors) (Ctors.neg_mem ?_)
    apply hCtors
    rw [← fgNsmul_mul]
    have hpow : d * ell ^ (m + b) = (ell ^ b * d) * ell ^ m := by
      rw [Nat.pow_add]; simp [Nat.mul_assoc, Nat.mul_comm]
    rw [hpow, fgNsmul_mul]
    exact ⟨fgNsmul hpos (ell ^ m) y, rfl⟩
  have hdz_zero : fgNsmul hpos d z = fgZero hpos := htors _ hdz_tors hdz_ctors
  have hdx_eq : fgNsmul hpos d x = fgNsmul hpos (ell ^ m) (fgNsmul hpos (ell ^ b * d) y) := by
    have h1 : fgAdd hpos (fgNsmul hpos d x) (fgNeg hpos (fgNsmul hpos d (fgNsmul hpos (ell ^ (m + b)) y))) =
        fgZero hpos := by
      simpa only [z, fgNsmul_add, fgNsmul_neg] using hdz_zero
    have h2 := fgAdd_neg_eq_zero_imp h1
    rw [h2, ← fgNsmul_mul, ← fgNsmul_mul]
    have hpow : d * ell ^ (m + b) = ell ^ m * (ell ^ b * d) := by
      rw [Nat.pow_add]; simp [Nat.mul_assoc, Nat.mul_comm]
    rw [hpow]
  have hdx_div : fgMulSub hpos (ell ^ m) (fgNsmul hpos d x) := ⟨_, hdx_eq⟩
  exact fgMulSub_cancel_coprime (gcd_one_pow_right hgcd m) hdx_div

private theorem part4c {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π)
    (Ctors : FGSubgroup r hpos)
    (htors : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    (c b d : Nat) (hgcd : Nat.gcd d ell = 1)
    (hCtors : ∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x)
    (hkill : ∀ N f, IsCocycle (K.torsMod N) f →
      IsCoboundary (K.torsMod N) (mapNsmul (K.torsMod N) (ell ^ c) f))
    (m : Nat) (x : FGAb r ds)
    (hcong : InCongLevel K (m + b + c) x) (hx_ctors : Ctors.mem x) :
    fgMulSub hpos (ell ^ m) x := by
  rcases (inCongLevel_iff_exists_gl K (m + b + c) x).mp hcong with ⟨f, hf, hcoh⟩
  exact part4_core_step K Ctors htors hgcd hCtors hx_ctors f hcoh (hkill (m + b + c) f hf)

private theorem ellAdic_mod_le {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j} {ell : Nat}
    {seq : Nat → FGAb r ds} (hseq : IsEllAdicElem hpos ell seq) :
    ∀ {m N : Nat}, m ≤ N →
      fgMulSub hpos (ell ^ m) (fgAdd hpos (seq N) (fgNeg hpos (seq m))) := by
  intro m N hle
  induction hle with
  | refl =>
    rw [fgAdd_neg]; exact ⟨fgZero hpos, by simp [fgNsmul, fgZero]⟩
  | @step k hmk ih =>
    have hstep : fgMulSub hpos (ell ^ m) (fgAdd hpos (seq (k + 1)) (fgNeg hpos (seq k))) :=
      fgMulSub_of_dvd (Nat.pow_dvd_pow ell hmk) (hseq k)
    have hadd := fgMulSub_add hstep ih
    rw [fgAdd_cancel_middle] at hadd
    exact hadd

private theorem part4a {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} (hell : 2 ≤ ell) {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π)
    (Ctors : FGSubgroup r hpos)
    (hfin : IsFiniteIndex hpos Ctors)
    (htors : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    (hmono : H1MonodromyTorsion K)
    (seq : Nat → FGAb r ds) (hseq : IsEllAdicElem hpos ell seq)
    (hmem : ∀ N, InCongLevel K N (seq N) ∧ Ctors.mem (seq N)) :
    EllAdicEq hpos ell seq (fun _ => fgZero hpos) := by
  rcases hfin with ⟨M, hMpos, hMsub⟩
  rcases exists_ell_pow_mul_dvd ell hell M hMpos with ⟨b, d, hMdvd, hgcd⟩
  have hCtors : ∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x :=
    fun x hx => hMsub x (fgMulSub_of_dvd hMdvd hx)
  -- Choose compatible G_ℓ-cocycles f N
  have hf_ex : ∀ N, ∃ f : Gl.Carrier → (K.torsMod N).ab.Carrier,
      IsCocycle (K.torsMod N) f ∧
      CohomEq (inflateMod π (K.torsMod N)) (K.kummer N (seq N)) (inflateCocycle π (K.torsMod N) f) :=
    fun N => (inCongLevel_iff_exists_gl K N (seq N)).mp (hmem N).1
  let f : ∀ N, Gl.Carrier → (K.torsMod N).ab.Carrier := fun N => Classical.choose (hf_ex N)
  have hf_coc : ∀ N, IsCocycle (K.torsMod N) (f N) := fun N => (Classical.choose_spec (hf_ex N)).1
  have hf_coh : ∀ N, CohomEq (inflateMod π (K.torsMod N)) (K.kummer N (seq N))
      (inflateCocycle π (K.torsMod N) (f N)) := fun N => (Classical.choose_spec (hf_ex N)).2
  have hf_compat : ∀ N, CohomEq (K.torsMod N) (fun q => (K.proj N).toFun (f (N + 1) q)) (f N) := by
    intro N
    apply (part1 Gk Gl π (K.torsMod N)).1
    · intro q₁ q₂
      dsimp only
      rw [hf_coc (N + 1) q₁ q₂, (K.proj N).map_add, (K.proj N).map_act]
    · exact hf_coc N
    · -- Inflated proj(f(N+1)) ~ proj(kummer(N+1)(seq(N+1))) ~ kummer N (seq(N+1)) ~ kummer N (seq N) ~ inflated (f N)
      let φ : GModHom (inflateMod π (K.torsMod (N + 1))) (inflateMod π (K.torsMod N)) := {
        toFun := (K.proj N).toFun
        map_add := (K.proj N).map_add
        map_act := fun g m => (K.proj N).map_act (π.toFun g) m
      }
      have h1 : CohomEq (inflateMod π (K.torsMod N))
          (inflateCocycle π (K.torsMod N) (fun q => (K.proj N).toFun (f (N + 1) q)))
          (fun g => (K.proj N).toFun (K.kummer (N + 1) (seq (N + 1)) g)) :=
        cohomEq_symm (gmodHom_cohomEq φ (hf_coh (N + 1)))
      have h2 := K.kummer_compat N (seq (N + 1))
      have h3 : CohomEq (inflateMod π (K.torsMod N))
          (K.kummer N (seq (N + 1))) (K.kummer N (seq N)) := by
        have hkd : CohomEq (inflateMod π (K.torsMod N))
            (K.kummer N (fgAdd hpos (seq (N + 1)) (fgNeg hpos (seq N))))
            (fun _ => (K.torsMod N).ab.zero) := (K.kummer_ker N _).mpr (hseq N)
        have hseq_eq : seq (N + 1) = fgAdd hpos (fgAdd hpos (seq (N + 1)) (fgNeg hpos (seq N))) (seq N) := by
          rw [fgAdd_assoc, fgAdd_comm hpos (fgNeg hpos (seq N)) (seq N), fgAdd_neg, fgAdd_zero]
        have ha : CohomEq (inflateMod π (K.torsMod N)) (K.kummer N (seq (N + 1)))
            (mapAdd (inflateMod π (K.torsMod N))
              (K.kummer N (fgAdd hpos (seq (N + 1)) (fgNeg hpos (seq N)))) (K.kummer N (seq N))) := by
          have h := K.kummer_add N (fgAdd hpos (seq (N + 1)) (fgNeg hpos (seq N))) (seq N)
          rw [← hseq_eq] at h
          exact h
        have hb : CohomEq (inflateMod π (K.torsMod N))
            (mapAdd (inflateMod π (K.torsMod N))
              (K.kummer N (fgAdd hpos (seq (N + 1)) (fgNeg hpos (seq N)))) (K.kummer N (seq N)))
            (mapAdd (inflateMod π (K.torsMod N)) (fun _ => (K.torsMod N).ab.zero) (K.kummer N (seq N))) :=
          cohomEq_add hkd (cohomEq_refl _ _)
        have hc : mapAdd (inflateMod π (K.torsMod N)) (fun _ => (K.torsMod N).ab.zero) (K.kummer N (seq N)) =
            K.kummer N (seq N) := by
          funext g; simp [mapAdd, inflateMod, (K.torsMod N).ab.zero_add]
        rw [hc] at hb
        exact cohomEq_trans ha hb
      exact cohomEq_trans h1 (cohomEq_trans h2 (cohomEq_trans h3 (hf_coh N)))
  rcases hmono f hf_coc hf_compat with ⟨e, he⟩
  intro m
  have hzero : fgNeg hpos (@fgZero r ds hpos) = @fgZero r ds hpos := by
    simp only [fgNeg, fgZero]
    apply Prod.ext
    · funext i; simp
    · funext j; apply Fin.ext; simp
  dsimp only
  rw [hzero, fgAdd_zero]
  have hN : fgMulSub hpos (ell ^ m) (seq (m + b + e)) :=
    part4_core_step K Ctors htors hgcd hCtors (hmem (m + b + e)).2
      (f (m + b + e)) (hf_coh (m + b + e)) (he (m + b + e))
  have hdiff : fgMulSub hpos (ell ^ m) (fgAdd hpos (seq (m + b + e)) (fgNeg hpos (seq m))) :=
    ellAdic_mod_le hseq (by omega)
  have hsub := fgMulSub_add hN (fgMulSub_neg hdiff)
  have hsimpl : fgAdd hpos (seq (m + b + e))
      (fgNeg hpos (fgAdd hpos (seq (m + b + e)) (fgNeg hpos (seq m)))) = seq m := by
    have h1 : fgAdd hpos (fgAdd hpos (seq (m + b + e)) (fgNeg hpos (seq m)))
        (fgAdd hpos (seq m) (fgNeg hpos (seq (m + b + e)))) = fgZero hpos := by
      rw [fgAdd_cancel_middle, fgAdd_neg]
    have hneg : fgNeg hpos (fgAdd hpos (seq (m + b + e)) (fgNeg hpos (seq m))) =
        fgAdd hpos (seq m) (fgNeg hpos (seq (m + b + e))) := by
      have h2 := congrArg (fun u => fgAdd hpos (fgNeg hpos (fgAdd hpos (seq (m + b + e)) (fgNeg hpos (seq m)))) u) h1
      rw [fgAdd_zero, ← fgAdd_assoc, fgAdd_comm hpos (fgNeg hpos _), fgAdd_neg, fgAdd_comm hpos (fgZero hpos), fgAdd_zero] at h2
      exact h2.symm
    rw [hneg, fgAdd_comm hpos (seq m), ← fgAdd_assoc, fgAdd_neg, fgAdd_comm hpos (fgZero hpos), fgAdd_zero]
  rw [hsimpl] at hsub
  exact hsub

/-! ### Finite canonical representatives for König's lemma in Part 4b -/

private def finList : ∀ n : Nat, List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

private theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => by simp [finList]
  | _ + 1, ⟨k + 1, hk⟩ => by
    simp only [finList, List.mem_cons, List.mem_map]
    right
    exact ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finList _, rfl⟩

private def piFinList : ∀ (r : Nat) (m : Nat), List (Fin r → Fin m)
  | 0, _ => [fun i => Fin.elim0 i]
  | r + 1, m =>
    (finList m).flatMap fun a =>
      (piFinList r m).map fun f =>
        fun i => Fin.cases a f i

private theorem mem_piFinList : ∀ {r m : Nat} (f : Fin r → Fin m), f ∈ piFinList r m
  | 0, _, f => by
    simp only [piFinList, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | r + 1, m, f => by
    simp only [piFinList, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, mem_finList (f 0), fun i => f i.succ, mem_piFinList _, ?_⟩
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl

private def depFinList : ∀ (ds : List Nat), List (∀ j : Fin ds.length, Fin (ds.get j))
  | [] => [fun j => Fin.elim0 j]
  | d :: ds =>
    (finList d).flatMap fun a =>
      (depFinList ds).map fun f =>
        fun j => Fin.cases a f j

private theorem mem_depFinList : ∀ {ds : List Nat} (f : ∀ j : Fin ds.length, Fin (ds.get j)),
    f ∈ depFinList ds
  | [], f => by
    simp only [depFinList, List.mem_singleton]
    funext j; exact Fin.elim0 j
  | _ :: _, f => by
    simp only [depFinList, List.mem_flatMap, List.mem_map]
    refine ⟨f ⟨0, Nat.zero_lt_succ _⟩, mem_finList _, fun j => f j.succ, mem_depFinList _, ?_⟩
    funext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro k; rfl

private abbrev CanonRep (r : Nat) (ds : List Nat) (ell N : Nat) : Type :=
  (Fin r → Fin (ell ^ N)) × (∀ j : Fin ds.length, Fin (ds.get j))

private def canonRepList (r : Nat) (ds : List Nat) (ell N : Nat) : List (CanonRep r ds ell N) :=
  (piFinList r (ell ^ N)).flatMap fun f => (depFinList ds).map fun t => (f, t)

private theorem mem_canonRepList {r : Nat} {ds : List Nat} {ell N : Nat}
    (c : CanonRep r ds ell N) : c ∈ canonRepList r ds ell N := by
  cases c with
  | mk f t =>
    simp only [canonRepList, List.mem_flatMap, List.mem_map]
    exact ⟨f, mem_piFinList f, t, mem_depFinList t, rfl⟩

private def canonToFG {r : Nat} {ds : List Nat} {ell N : Nat}
    (c : CanonRep r ds ell N) : FGAb r ds :=
  (fun i => ((c.1 i).val : Int), c.2)

private def fgToCanon {r : Nat} {ds : List Nat} {ell : Nat} (hell : 2 ≤ ell)
    (N : Nat) (x : FGAb r ds) : CanonRep r ds ell N :=
  let M : Nat := ell ^ N
  have hMpos : 0 < M := Nat.pow_pos (by omega)
  (fun i =>
    let rem : Int := x.1 i % (M : Int)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg (x.1 i) (by omega)
    have hremLt : rem < (M : Int) := Int.emod_lt_of_pos (x.1 i) (by omega)
    ⟨rem.toNat, by omega⟩,
   x.2)

private theorem fgToCanon_mod {r : Nat} {ds : List Nat} {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} (hell : 2 ≤ ell) (N : Nat) (x : FGAb r ds) :
    fgMulSub hpos (ell ^ N) (fgAdd hpos x (fgNeg hpos (canonToFG (fgToCanon hell N x)))) := by
  let M : Nat := ell ^ N
  have hMpos : 0 < M := Nat.pow_pos (by omega)
  refine ⟨(fun i => x.1 i / (M : Int), fun j => ⟨0, hpos j⟩), ?_⟩
  simp only [fgAdd, fgNeg, fgNsmul, canonToFG, fgToCanon]
  congr 1
  · funext i
    have hMne : (M : Int) ≠ 0 := by omega
    have hrem0 : 0 ≤ x.1 i % (M : Int) := Int.emod_nonneg (x.1 i) hMne
    have hdiv := Int.mul_ediv_add_emod (x.1 i) (M : Int)
    simp only [M] at hrem0 hdiv ⊢
    omega
  · funext j
    apply Fin.ext
    simp only [Nat.mul_zero, Nat.zero_mod]
    have hlt := (x.2 j).isLt
    have hsum : (x.2 j).val + (ds.get j - (x.2 j).val) = ds.get j := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.mod_self]

private theorem exists_inf_in_list {α : Type} (P : Nat → α → Prop) :
    ∀ (L : List α), (∀ K, ∃ a ∈ L, P K a) →
      (∀ K₁ K₂ a, K₁ ≤ K₂ → P K₂ a → P K₁ a) →
      ∃ a ∈ L, ∀ K, P K a := by
  intro L
  induction L with
  | nil =>
    intro h _
    rcases h 0 with ⟨_, hmem, _⟩
    cases hmem
  | cons x xs ih =>
    intro hall hmono
    by_cases hx : ∀ K, P K x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · have hnot : ∃ K0, ¬ P K0 x := Classical.byContradiction fun h => hx fun K =>
        Classical.byContradiction fun hk => h ⟨K, hk⟩
      rcases hnot with ⟨K0, hK0⟩
      have hxs : ∀ K, ∃ a ∈ xs, P K a := by
        intro K
        rcases hall (max K K0) with ⟨a, hmem, ha⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact False.elim (hK0 (hmono K0 (max K K0) a (Nat.le_max_right K K0) ha))
        · exact ⟨a, hmem', hmono K (max K K0) a (Nat.le_max_left K K0) ha⟩
      rcases ih hxs hmono with ⟨a, hmem, ha⟩
      exact ⟨a, List.mem_cons_of_mem x hmem, ha⟩

private theorem part4b {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    {ell : Nat} (hell : 2 ≤ ell) {Gk Gl : Grp} {π : GrpQuot Gk Gl}
    (K : KummerSystem r hpos ell Gk Gl π)
    (Ctors : FGSubgroup r hpos)
    (hfin : IsFiniteIndex hpos Ctors)
    (htors : ∀ x, IsEllTors hpos ell x → Ctors.mem x → x = fgZero hpos)
    (hmono : H1MonodromyTorsion K) (m : Nat) :
    ∃ N : Nat, m ≤ N ∧ ∀ x, InCongLevel K N x → Ctors.mem x → fgMulSub hpos (ell ^ m) x := by
  rcases hfin with ⟨M, hMpos, hMsub⟩
  rcases exists_ell_pow_mul_dvd ell hell M hMpos with ⟨b, d, hMdvd, hgcd⟩
  have hCtors : ∀ x, fgMulSub hpos (ell ^ b * d) x → Ctors.mem x :=
    fun x hx => hMsub x (fgMulSub_of_dvd hMdvd hx)
  apply Classical.byContradiction
  intro hno
  have hbad : ∀ N, m ≤ N → ∃ x, InCongLevel K N x ∧ Ctors.mem x ∧ ¬ fgMulSub hpos (ell ^ m) x := by
    intro N hle
    apply Classical.byContradiction
    intro hall
    apply hno
    refine ⟨N, hle, fun x hc hct => Classical.byContradiction fun hnm => hall ⟨x, hc, hct, hnm⟩⟩
  -- For level k, a canonical rep c at level k+b is "extensible to level L" if there is a bad x at level L+b+m
  -- congruent to c mod ell^(k+b).
  let GoodAt (k L : Nat) (c : CanonRep r ds ell (k + b)) : Prop :=
    ∃ x : FGAb r ds, InCongLevel K (L + b + m) x ∧ Ctors.mem x ∧ ¬ fgMulSub hpos (ell ^ m) x ∧
      fgMulSub hpos (ell ^ (k + b)) (fgAdd hpos x (fgNeg hpos (canonToFG c)))
  have hGood_mono : ∀ k L₁ L₂ c, L₁ ≤ L₂ → GoodAt k L₂ c → GoodAt k L₁ c := by
    intro k L₁ L₂ c hle ⟨x, hcong, hct, hnm, hmod⟩
    exact ⟨x, inCongLevel_le K (by omega) hcong, hct, hnm, hmod⟩
  -- Level 0: exists c0 with ∀ L, GoodAt 0 L c0
  have h0 : ∃ c : CanonRep r ds ell (0 + b), ∀ L, GoodAt 0 L c := by
    have hall : ∀ L, ∃ c ∈ canonRepList r ds ell (0 + b), GoodAt 0 L c := by
      intro L
      rcases hbad (L + b + m) (by omega) with ⟨x, hcong, hct, hnm⟩
      exact ⟨fgToCanon hell (0 + b) x, mem_canonRepList _, x, hcong, hct, hnm, fgToCanon_mod hell (0 + b) x⟩
    rcases exists_inf_in_list (GoodAt 0) (canonRepList r ds ell (0 + b)) hall (hGood_mono 0) with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  -- Step: given c at level k with ∀ L, GoodAt k L c, find c' at level k+1 with ∀ L, GoodAt (k+1) L c'
  -- and c' ≡ c mod ell^(k+b)
  have hstep : ∀ k (c : CanonRep r ds ell (k + b)), (∀ L, GoodAt k L c) →
      ∃ c' : CanonRep r ds ell ((k + 1) + b),
        (∀ L, GoodAt (k + 1) L c') ∧
        fgMulSub hpos (ell ^ (k + b)) (fgAdd hpos (canonToFG c') (fgNeg hpos (canonToFG c))) := by
    intro k c hc
    let P (L : Nat) (c' : CanonRep r ds ell ((k + 1) + b)) : Prop :=
      GoodAt (k + 1) L c' ∧
      fgMulSub hpos (ell ^ (k + b)) (fgAdd hpos (canonToFG c') (fgNeg hpos (canonToFG c)))
    have hP_mono : ∀ L₁ L₂ c', L₁ ≤ L₂ → P L₂ c' → P L₁ c' :=
      fun L₁ L₂ c' hle ⟨hg, hm⟩ => ⟨hGood_mono (k + 1) L₁ L₂ c' hle hg, hm⟩
    have hall : ∀ L, ∃ c' ∈ canonRepList r ds ell ((k + 1) + b), P L c' := by
      intro L
      rcases hc L with ⟨x, hcong, hct, hnm, hmod⟩
      let c' := fgToCanon hell ((k + 1) + b) x
      have hmod' : fgMulSub hpos (ell ^ ((k + 1) + b)) (fgAdd hpos x (fgNeg hpos (canonToFG c'))) :=
        fgToCanon_mod hell ((k + 1) + b) x
      have hmod'_down : fgMulSub hpos (ell ^ (k + b)) (fgAdd hpos x (fgNeg hpos (canonToFG c'))) :=
        fgMulSub_of_dvd (Nat.pow_dvd_pow ell (by omega)) hmod'
      have hcompat : fgMulSub hpos (ell ^ (k + b)) (fgAdd hpos (canonToFG c') (fgNeg hpos (canonToFG c))) := by
        have hsub := fgMulSub_add (fgMulSub_neg hmod'_down) hmod
        have hneg : fgNeg hpos (fgAdd hpos x (fgNeg hpos (canonToFG c'))) =
            fgAdd hpos (canonToFG c') (fgNeg hpos x) := by
          have h1 : fgAdd hpos (fgAdd hpos x (fgNeg hpos (canonToFG c')))
              (fgAdd hpos (canonToFG c') (fgNeg hpos x)) = fgZero hpos := by
            rw [fgAdd_cancel_middle, fgAdd_neg]
          have h2 := congrArg (fun u => fgAdd hpos (fgNeg hpos (fgAdd hpos x (fgNeg hpos (canonToFG c')))) u) h1
          rw [fgAdd_zero, ← fgAdd_assoc, fgAdd_comm hpos (fgNeg hpos _), fgAdd_neg, fgAdd_comm hpos (fgZero hpos), fgAdd_zero] at h2
          exact h2.symm
        rw [hneg, fgAdd_cancel_middle] at hsub
        exact hsub
      exact ⟨c', mem_canonRepList _, ⟨x, hcong, hct, hnm, hmod'⟩, hcompat⟩
    rcases exists_inf_in_list P (canonRepList r ds ell ((k + 1) + b)) hall hP_mono with ⟨c', _, hc'⟩
    exact ⟨c', fun L => (hc' L).1, (hc' 0).2⟩
  -- Build the infinite sequence by recursion
  let build : ∀ k : Nat, { c : CanonRep r ds ell (k + b) // ∀ L, GoodAt k L c } :=
    Nat.rec
      ⟨Classical.choose h0, Classical.choose_spec h0⟩
      (fun k prev =>
        let hex := hstep k prev.1 prev.2
        ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩)
  have hbuild_compat : ∀ k,
      fgMulSub hpos (ell ^ (k + b))
        (fgAdd hpos (canonToFG (build (k + 1)).1) (fgNeg hpos (canonToFG (build k).1))) := by
    intro k
    exact (Classical.choose_spec (hstep k (build k).1 (build k).2)).2
  let seq : Nat → FGAb r ds := fun k => fgNsmul hpos d (canonToFG (build k).1)
  have hseq_adic : IsEllAdicElem hpos ell seq := by
    intro k
    simp only [seq, ← fgNsmul_neg, ← fgNsmul_add]
    exact fgMulSub_nsmul d (fgMulSub_of_dvd (Nat.pow_dvd_pow ell (by omega)) (hbuild_compat k))
  have hseq_mem : ∀ k, InCongLevel K k (seq k) ∧ Ctors.mem (seq k) := by
    intro k
    rcases (build k).2 k with ⟨x, hcong, hct, _, hmod⟩
    have hdx_mod : fgMulSub hpos (ell ^ (k + b) * d)
        (fgAdd hpos (seq k) (fgNeg hpos (fgNsmul hpos d x))) := by
      have h1 : fgMulSub hpos (ell ^ (k + b)) (fgAdd hpos (canonToFG (build k).1) (fgNeg hpos x)) := by
        have hneg : fgAdd hpos (canonToFG (build k).1) (fgNeg hpos x) =
            fgNeg hpos (fgAdd hpos x (fgNeg hpos (canonToFG (build k).1))) := by
          have h1 : fgAdd hpos (fgAdd hpos x (fgNeg hpos (canonToFG (build k).1)))
              (fgAdd hpos (canonToFG (build k).1) (fgNeg hpos x)) = fgZero hpos := by
            rw [fgAdd_cancel_middle, fgAdd_neg]
          have h2 := congrArg (fun u => fgAdd hpos (fgNeg hpos (fgAdd hpos x (fgNeg hpos (canonToFG (build k).1)))) u) h1
          rw [fgAdd_zero, ← fgAdd_assoc, fgAdd_comm hpos (fgNeg hpos _), fgAdd_neg, fgAdd_comm hpos (fgZero hpos), fgAdd_zero] at h2
          exact h2
        rw [hneg]
        exact fgMulSub_neg hmod
      rcases h1 with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      simp only [seq, ← fgNsmul_neg, ← fgNsmul_add, hy, ← fgNsmul_mul, Nat.mul_comm]
    constructor
    · have hdx_cong : InCongLevel K k (fgNsmul hpos d x) :=
        inCongLevel_nsmul K k d (inCongLevel_le K (by omega) hcong)
      have hdvd_k : ell ^ k ∣ ell ^ (k + b) * d :=
        Nat.dvd_trans (Nat.pow_dvd_pow ell (by omega)) (Nat.dvd_mul_right _ d)
      exact inCongLevel_of_mod_eq K k hdx_cong (fgMulSub_of_dvd hdvd_k hdx_mod)
    · have hdvd_b : ell ^ b * d ∣ ell ^ (k + b) * d :=
        Nat.mul_dvd_mul_right (Nat.pow_dvd_pow ell (by omega)) d
      have hdiff_ct : Ctors.mem (fgAdd hpos (seq k) (fgNeg hpos (fgNsmul hpos d x))) :=
        hCtors _ (fgMulSub_of_dvd hdvd_b hdx_mod)
      have hdx_ct : Ctors.mem (fgNsmul hpos d x) := fgSubgroup_nsmul Ctors d hct
      have hadd := Ctors.add_mem hdiff_ct hdx_ct
      rw [fgAdd_assoc, fgAdd_comm hpos (fgNeg hpos _) _, fgAdd_neg, fgAdd_zero] at hadd
      exact hadd
  have hzero_seq := part4a hell K Ctors ⟨M, hMpos, hMsub⟩ htors hmono seq hseq_adic hseq_mem m
  have hneg0 : fgNeg hpos (@fgZero r ds hpos) = @fgZero r ds hpos := by
    simp only [fgNeg, fgZero]
    apply Prod.ext
    · funext i; simp
    · funext j; apply Fin.ext; simp
  dsimp only at hzero_seq
  rw [hneg0, fgAdd_zero] at hzero_seq
  -- At level m, seq m ≡ d * x mod ell^m, so ell^m ∣ d * x, hence ell^m ∣ x, contradiction!
  rcases (build m).2 m with ⟨x, _, _, hnm, hmod⟩
  have hdx_mod : fgMulSub hpos (ell ^ m) (fgAdd hpos (fgNsmul hpos d x) (fgNeg hpos (seq m))) := by
    have h1 := fgMulSub_nsmul d (fgMulSub_of_dvd (Nat.pow_dvd_pow ell (Nat.le_add_right m b)) hmod)
    simpa only [seq, fgNsmul_add, fgNsmul_neg] using h1
  have hdx_div : fgMulSub hpos (ell ^ m) (fgNsmul hpos d x) := by
    have h1 := fgMulSub_add hdx_mod hzero_seq
    rw [fgAdd_assoc, fgAdd_comm hpos (fgNeg hpos _) _, fgAdd_neg, fgAdd_zero] at h1
    exact h1
  exact hnm (fgMulSub_cancel_coprime (gcd_one_pow_right hgcd m) hdx_div)

/-! ### Part 5: Global profinite = congruence topology via prime-power decomposition -/

private theorem exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p : Nat, IsPrime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hnot : ¬ (∀ a b, m = a * b → a = 1 ∨ b = 1) := fun h => hp ⟨hm, h⟩
      have hex : ∃ a b, m = a * b ∧ a ≠ 1 ∧ b ≠ 1 :=
        Classical.byContradiction fun h => hnot fun a b hab =>
          Classical.byContradiction fun h1 =>
            h ⟨a, b, hab, fun ha => h1 (Or.inl ha), fun hb => h1 (Or.inr hb)⟩
      rcases hex with ⟨a, b, hab, ha1, hb1⟩
      have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hab; omega
      have hb0 : b ≠ 0 := by intro h0; subst h0; simp at hab; omega
      have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      have halt : a < m := by
        have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb2
        omega
      rcases ih a halt ha2 with ⟨p, hpp, hpdvd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpdvd ⟨b, hab⟩⟩

private theorem prime_pow_extract (p : Nat) (hp : IsPrime p) :
    ∀ m : Nat, 1 ≤ m → ∃ e m' : Nat, m = p ^ e * m' ∧ Nat.gcd m' p = 1 ∧ 1 ≤ m' := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hdvd : p ∣ m
    · rcases hdvd with ⟨k, hk⟩
      have hkpos : 1 ≤ k := by
        rcases k with _ | k
        · simp at hk; omega
        · omega
      have hklt : k < m := by
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp.1
        omega
      rcases ih k hklt hkpos with ⟨e, m', hkm', hgcd, hm'pos⟩
      refine ⟨e + 1, m', ?_, hgcd, hm'pos⟩
      rw [hk, hkm', Nat.pow_succ]; simp [Nat.mul_comm, Nat.mul_left_comm]
    · have hpm : Nat.gcd m p = 1 := by
        rcases Nat.gcd_dvd_right m p with ⟨q, hq⟩
        rcases hp.2 (Nat.gcd m p) q hq with h1 | h1
        · exact h1
        · subst h1
          rw [Nat.mul_one] at hq
          exact False.elim (hdvd (by rw [hq]; exact Nat.gcd_dvd_left m p))
      exact ⟨0, m, by simp, hpm, hm⟩

private theorem isPrime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, fun a b hab => ?_⟩
  rcases a with _ | _ | a
  · simp at hab
  · exact Or.inl rfl
  · rcases b with _ | _ | b
    · simp at hab
    · exact Or.inr rfl
    · have : 4 ≤ (a + 2) * (b + 2) := Nat.mul_le_mul (Nat.le_add_left 2 a) (Nat.le_add_left 2 b)
      rw [← hab] at this
      omega

private theorem cong_contains_mulSub {r : Nat} {ds : List Nat}
    {hpos : ∀ j : Fin ds.length, 0 < ds.get j}
    (Cong : FGSubgroup r hpos → Prop)
    (hinter : ∀ C₁ C₂, Cong C₁ → Cong C₂ →
      ∃ C₃, Cong C₃ ∧ ∀ x, C₃.mem x → C₁.mem x ∧ C₂.mem x)
    (hprime : ∀ (ell e : Nat), IsPrime ell → ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos (ell ^ e) x) :
    ∀ m : Nat, 1 ≤ m → ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos m x := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      rcases hprime 2 0 isPrime_two with ⟨C, hC, hsub⟩
      exact ⟨C, hC, hsub⟩
    · have hm2 : 2 ≤ m := by omega
      rcases exists_prime_dvd m hm2 with ⟨p, hp, hpdvd⟩
      rcases prime_pow_extract p hp m hm with ⟨e, m', hmeq, hgcd_p, hm'pos⟩
      have he_pos : 1 ≤ e := by
        rcases e with _ | e
        · simp at hmeq
          subst hmeq
          have : p ∣ Nat.gcd m p := Nat.dvd_gcd hpdvd (Nat.dvd_refl p)
          rw [hgcd_p] at this
          have := Nat.dvd_one.mp this
          have := hp.1
          omega
        · omega
      have hpe_ge2 : 2 ≤ p ^ e := by
        have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he_pos
        rw [Nat.pow_one] at h1
        have := hp.1
        omega
      have hm'lt : m' < m := by
        have : 2 * m' ≤ p ^ e * m' := Nat.mul_le_mul_right m' hpe_ge2
        omega
      rcases hprime p e hp with ⟨C₁, hC₁, hsub₁⟩
      rcases ih m' hm'lt hm'pos with ⟨C₂, hC₂, hsub₂⟩
      rcases hinter C₁ C₂ hC₁ hC₂ with ⟨C₃, hC₃, hsub₃⟩
      refine ⟨C₃, hC₃, fun x hx => ?_⟩
      rw [hmeq]
      have hgcd_pe : Nat.gcd (p ^ e) m' = 1 := by
        rw [Nat.gcd_comm]
        exact gcd_one_pow_right hgcd_p e
      exact fgMulSub_mul_of_coprime hgcd_pe (hsub₁ x (hsub₃ x hx).1) (hsub₂ x (hsub₃ x hx).2)

private theorem part5 (r : Nat) (ds : List Nat) (hpos : ∀ j : Fin ds.length, 0 < ds.get j)
    (Cong : FGSubgroup r hpos → Prop)
    (hfin : ∀ C, Cong C → IsFiniteIndex hpos C)
    (hinter : ∀ C₁ C₂, Cong C₁ → Cong C₂ →
      ∃ C₃, Cong C₃ ∧ ∀ x, C₃.mem x → C₁.mem x ∧ C₂.mem x)
    (hprime : ∀ (ell e : Nat), IsPrime ell → ∃ C, Cong C ∧ ∀ x, C.mem x → fgMulSub hpos (ell ^ e) x)
    (U : FGSubgroup r hpos) :
    IsFiniteIndex hpos U ↔ ∃ C, Cong C ∧ ∀ x, C.mem x → U.mem x := by
  constructor
  · rintro ⟨m, hm, hU⟩
    rcases cong_contains_mulSub Cong hinter hprime m hm with ⟨C, hC, hCsub⟩
    exact ⟨C, hC, fun x hx => hU x (hCsub x hx)⟩
  · rintro ⟨C, hC, hCU⟩
    rcases hfin C hC with ⟨m, hm, hCm⟩
    exact ⟨m, hm, fun x hx => hCU x (hCm x hx)⟩

end OMA.S_mo_356334.Proof

theorem OMA.solution : type_of% @OMA.S_mo_356334.main :=
  ⟨OMA.S_mo_356334.Proof.part1,
   OMA.S_mo_356334.Proof.part2,
   OMA.S_mo_356334.Proof.part3,
   fun _ _ _ _ hell _ _ _ K Ctors hfin htors =>
     ⟨fun hmono =>
       ⟨OMA.S_mo_356334.Proof.part4a hell K Ctors hfin htors hmono,
        OMA.S_mo_356334.Proof.part4b hell K Ctors hfin htors hmono⟩,
      OMA.S_mo_356334.Proof.part4c K Ctors htors⟩,
   OMA.S_mo_356334.Proof.part5⟩


