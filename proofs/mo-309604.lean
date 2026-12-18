import OMAStatements.S_mo_309604

namespace OMA.S_mo_309604

/-! ## Part 1: Finite sums and general 2^n-Bockstein -/

private lemma sumFinInt_zero : ∀ {n : Nat}, sumFinInt (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumFinInt, sumFinInt_zero (n := n), Int.add_zero]

private lemma sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private lemma sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih]
    omega

private lemma sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih]
    omega

private lemma sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih, Int.mul_add]

private lemma sumFinInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFinInt (fun i => f i * c) = sumFinInt f * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ n ih =>
    simp only [sumFinInt]
    rw [ih, Int.add_mul]

private lemma sumFinInt_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
    sumFinInt (fun j => sumFinInt (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinInt]
    exact (sumFinInt_zero (n := n)).symm
  | succ m ih =>
    simp only [sumFinInt]
    rw [ih, ← sumFinInt_add]

private lemma cobd_cobd_eq_zero {r : Nat → Nat}
    {bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int}
    (hcc : IsChainComplex r bd) (k : Nat) (φ : Fin (r k) → Int) (j : Fin (r (k + 2))) :
    cobd bd (k + 1) (cobd bd k φ) j = 0 := by
  unfold cobd
  have h1 : sumFinInt (fun t => bd (k + 1) t j * sumFinInt (fun i => bd k i t * φ i)) =
      sumFinInt (fun t => sumFinInt (fun i => (bd k i t * bd (k + 1) t j) * φ i)) := by
    apply sumFinInt_congr
    intro t
    rw [← sumFinInt_mul_left]
    apply sumFinInt_congr
    intro i
    rw [Int.mul_comm (bd (k + 1) t j), Int.mul_assoc, Int.mul_comm (φ i) (bd (k + 1) t j),
        ← Int.mul_assoc]
  rw [h1, sumFinInt_comm]
  have h2 : sumFinInt (fun i => sumFinInt (fun t => (bd k i t * bd (k + 1) t j) * φ i)) =
      sumFinInt (fun _ : Fin (r k) => (0 : Int)) := by
    apply sumFinInt_congr
    intro i
    rw [sumFinInt_mul_right, hcc k i j, Int.zero_mul]
  rw [h2, sumFinInt_zero]

private lemma cobd_add {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ₁ φ₂ : Fin (r k) → Int) (j : Fin (r (k + 1))) :
    cobd bd k (fun i => φ₁ i + φ₂ i) j = cobd bd k φ₁ j + cobd bd k φ₂ j := by
  unfold cobd
  rw [← sumFinInt_add]
  apply sumFinInt_congr
  intro i
  rw [Int.mul_add]

private lemma cobd_sub {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (φ₁ φ₂ : Fin (r k) → Int) (j : Fin (r (k + 1))) :
    cobd bd k (fun i => φ₁ i - φ₂ i) j = cobd bd k φ₁ j - cobd bd k φ₂ j := by
  unfold cobd
  rw [← sumFinInt_sub]
  apply sumFinInt_congr
  intro i
  rw [Int.mul_sub]

private lemma cobd_mul_left {r : Nat → Nat} (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int)
    (k : Nat) (c : Int) (φ : Fin (r k) → Int) (j : Fin (r (k + 1))) :
    cobd bd k (fun i => c * φ i) j = c * cobd bd k φ j := by
  unfold cobd
  rw [← sumFinInt_mul_left]
  apply sumFinInt_congr
  intro i
  rw [← Int.mul_assoc, Int.mul_comm (bd k i j) c, Int.mul_assoc]

private lemma pow2_pos (n : Nat) : (0 : Int) < ((2 ^ n : Nat) : Int) := by
  have h : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  omega

private lemma eq_mul_div_of_mod_eq_zero {a m : Int} (_hm : 0 < m) (h : a % m = 0) :
    a = m * (a / m) := by
  have hdiv := Int.mul_ediv_add_emod a m
  omega

private lemma mul_ediv_cancel_left_pos {m q : Int} (hm : 0 < m) : (m * q) / m = q := by
  exact Int.mul_ediv_cancel_left q (by omega)

private lemma mod_two_sub_eq_zero_of_even {a b : Int} (h : (a - b) % 2 = 0) :
    (a % 2 - b % 2) % 2 = 0 := by
  omega

private lemma part1 :
    ∀ (n : Nat) (r : Nat → Nat) (bd : ∀ k, Fin (r k) → Fin (r (k + 1)) → Int),
      IsChainComplex r bd →
      (∀ (k : Nat) (φ : Fin (r k) → Int),
        IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ →
        IsCocycleMod 2 bd (k + 1) (bockstein n bd k φ)) ∧
      (∀ (k : Nat) (φ₁ φ₂ : Fin (r k) → Int),
        IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ₁ →
        (∀ i, (φ₂ i - φ₁ i) % ((2 ^ n : Nat) : Int) = 0) →
        CohomEqMod 2 bd k (bockstein n bd k φ₂) (bockstein n bd k φ₁)) ∧
      (∀ (k : Nat) (φ : Fin (r (k + 1)) → Int),
        IsCoboundaryMod ((2 ^ n : Nat) : Int) bd k φ →
        IsCoboundaryMod 2 bd (k + 1) (bockstein n bd (k + 1) φ)) ∧
      (∀ (k : Nat) (φ₁ φ₂ : Fin (r k) → Int),
        IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ₁ →
        IsCocycleMod ((2 ^ n : Nat) : Int) bd k φ₂ →
        ∀ j, (bockstein n bd k (fun i => φ₁ i + φ₂ i) j -
          (bockstein n bd k φ₁ j + bockstein n bd k φ₂ j)) % 2 = 0) := by
  intro n r bd hcc
  let m : Int := ((2 ^ n : Nat) : Int)
  have hm : 0 < m := pow2_pos n
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1a) bockstein maps mod-m cocycles to mod-2 cocycles
    intro k φ hφ j
    let q : Fin (r (k + 1)) → Int := fun i => cobd bd k φ i / m
    have hφ_eq : cobd bd k φ = fun i => m * q i := by
      funext i
      exact eq_mul_div_of_mod_eq_zero hm (hφ i)
    have hq_zero : cobd bd (k + 1) q j = 0 := by
      have h0 : m * cobd bd (k + 1) q j = 0 := by
        rw [← cobd_mul_left, ← hφ_eq, cobd_cobd_eq_zero hcc]
      rcases Int.mul_eq_zero.mp h0 with hm0 | hq0
      · omega
      · exact hq0
    let d : Fin (r (k + 1)) → Int := fun i => q i / 2
    have hqb : bockstein n bd k φ = fun i => q i - 2 * d i := by
      funext i
      change q i % 2 = q i - 2 * (q i / 2)
      have := Int.mul_ediv_add_emod (q i) 2
      omega
    rw [hqb, cobd_sub, hq_zero, cobd_mul_left]
    omega
  · -- (1b) lift independence
    intro k φ₁ φ₂ hφ₁ hdiff
    let d : Fin (r k) → Int := fun i => (φ₂ i - φ₁ i) / m
    have hφ₂ : φ₂ = fun i => φ₁ i + m * d i := by
      funext i
      have := eq_mul_div_of_mod_eq_zero hm (hdiff i)
      show φ₂ i = φ₁ i + m * ((φ₂ i - φ₁ i) / m)
      omega
    refine ⟨d, fun j => ?_⟩
    have hc : cobd bd k φ₂ j = cobd bd k φ₁ j + m * cobd bd k d j := by
      rw [hφ₂, cobd_add, cobd_mul_left]
    have hq₁ : cobd bd k φ₁ j = m * (cobd bd k φ₁ j / m) :=
      eq_mul_div_of_mod_eq_zero hm (hφ₁ j)
    have hc' : cobd bd k φ₂ j = m * (cobd bd k φ₁ j / m + cobd bd k d j) := by
      calc cobd bd k φ₂ j = cobd bd k φ₁ j + m * cobd bd k d j := hc
        _ = m * (cobd bd k φ₁ j / m) + m * cobd bd k d j := congrArg (· + _) hq₁
        _ = m * (cobd bd k φ₁ j / m + cobd bd k d j) := (Int.mul_add _ _ _).symm
    have hdiv : cobd bd k φ₂ j / m = cobd bd k φ₁ j / m + cobd bd k d j := by
      rw [hc', mul_ediv_cancel_left_pos hm]
    change (cobd bd k φ₂ j / m % 2 - cobd bd k φ₁ j / m % 2 - cobd bd k d j) % 2 = 0
    rw [hdiv]
    omega
  · -- (1c) vanishes on mod-m coboundaries
    intro k φ ⟨ψ, hψ⟩
    let d : Fin (r (k + 1)) → Int := fun j => (φ j - cobd bd k ψ j) / m
    have hφ : φ = fun j => cobd bd k ψ j + m * d j := by
      funext j
      have := eq_mul_div_of_mod_eq_zero hm (hψ j)
      show φ j = cobd bd k ψ j + m * ((φ j - cobd bd k ψ j) / m)
      omega
    refine ⟨d, fun j => ?_⟩
    have hc : cobd bd (k + 1) φ j = m * cobd bd (k + 1) d j := by
      rw [hφ, cobd_add, cobd_cobd_eq_zero hcc, Int.zero_add, cobd_mul_left]
    change ((cobd bd (k + 1) φ j / m) % 2 - cobd bd (k + 1) d j) % 2 = 0
    rw [hc, mul_ediv_cancel_left_pos hm]
    omega
  · -- (1d) additivity
    intro k φ₁ φ₂ hφ₁ hφ₂ j
    have hq₁ : cobd bd k φ₁ j = m * (cobd bd k φ₁ j / m) :=
      eq_mul_div_of_mod_eq_zero hm (hφ₁ j)
    have hq₂ : cobd bd k φ₂ j = m * (cobd bd k φ₂ j / m) :=
      eq_mul_div_of_mod_eq_zero hm (hφ₂ j)
    have hc : cobd bd k (fun i => φ₁ i + φ₂ i) j =
        m * (cobd bd k φ₁ j / m + cobd bd k φ₂ j / m) := by
      calc cobd bd k (fun i => φ₁ i + φ₂ i) j
          = cobd bd k φ₁ j + cobd bd k φ₂ j := cobd_add bd k φ₁ φ₂ j
        _ = m * (cobd bd k φ₁ j / m) + m * (cobd bd k φ₂ j / m) :=
            congr (congrArg (· + ·) hq₁) hq₂
        _ = m * (cobd bd k φ₁ j / m + cobd bd k φ₂ j / m) := (Int.mul_add _ _ _).symm
    change ((cobd bd k (fun i => φ₁ i + φ₂ i) j / m) % 2 -
      ((cobd bd k φ₁ j / m) % 2 + (cobd bd k φ₂ j / m) % 2)) % 2 = 0
    rw [hc, mul_ediv_cancel_left_pos hm]
    omega

/-! ## Part 2: RP^5 and RP^4 -/

private lemma part2 :
    IsChainComplex rRP5 bdRP5 ∧
    IsChainComplex rRP4 bdRP4 ∧
    IsCocycleMod 4 bdRP5 1 cocycleRP5 ∧
    ¬ IsCoboundaryMod 2 bdRP5 1 (bockstein 2 bdRP5 1 cocycleRP5) ∧
    (∀ a : Fin (rRP5 1) → Int, a 0 % 2 ≠ 0 →
      ¬ IsCoboundaryMod 2 bdRP5 1 (bockstein 1 bdRP5 1 a)) ∧
    (∀ c : Fin (rRP4 4) → Int, bdApply bdRP4 3 c = (fun _ => 0) → c 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i j
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | k + 6 => exact Fin.elim0 i
  · intro k i j
    match k with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | k + 5 => exact Fin.elim0 i
  · intro j
    rfl
  · rintro ⟨ψ, hψ⟩
    have h0 := hψ 0
    change (1 - (0 + 2 * ψ 0)) % 2 = 0 at h0
    omega
  · intro a ha ⟨ψ, hψ⟩
    have h0 := hψ 0
    change (((0 + 2 * a 0) / 2) % 2 - (0 + 2 * ψ 0)) % 2 = 0 at h0
    omega
  · intro c hc
    have h0 : bdApply bdRP4 3 c 0 = 0 := congrFun hc 0
    change 0 + 2 * c 0 = 0 at h0
    omega

/-! ## Part 3: M = (S^1 × CP^2) # (L(4,1) × S^2) -/

private lemma isChainComplex_M : IsChainComplex rM bdM := by
  intro k i j
  match k with
  | 0 => simp [bdM, sumFinInt]
  | 1 => simp [bdM, sumFinInt]
  | 2 => simp [bdM, sumFinInt]
  | 3 => simp [bdM, sumFinInt]
  | 4 => exact Fin.elim0 j
  | 5 => exact Fin.elim0 j
  | k + 6 => exact Fin.elim0 i

private lemma pdPairM_nondeg :
    ∀ k : Nat, k ≤ 5 → ∀ a : Fin (rM k) → Bool,
      (∃ i, a i = true) → ∃ b : Fin (rM (5 - k)) → Bool, pdPairM k a b = true := by
  intro k hk a ⟨i, hi⟩
  match k with
  | 0 =>
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 =>
      refine ⟨fun _ => true, ?_⟩
      simp [pdPairM]; exact hi
  | 1 =>
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 =>
      refine ⟨fun j => j.val == 0, ?_⟩
      simp [pdPairM]; exact hi
    | 1 =>
      refine ⟨fun j => j.val == 1, ?_⟩
      simp [pdPairM]; exact hi
  | 2 =>
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 =>
      refine ⟨fun j => j.val == 0, ?_⟩
      simp [pdPairM]; exact hi
    | 1 =>
      refine ⟨fun j => j.val == 2, ?_⟩
      simp [pdPairM]; exact hi
    | 2 =>
      refine ⟨fun j => j.val == 1, ?_⟩
      simp [pdPairM]; exact hi
  | 3 =>
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 =>
      refine ⟨fun j => j.val == 0, ?_⟩
      simp [pdPairM]; exact hi
    | 1 =>
      refine ⟨fun j => j.val == 2, ?_⟩
      simp [pdPairM]; exact hi
    | 2 =>
      refine ⟨fun j => j.val == 1, ?_⟩
      simp [pdPairM]; exact hi
  | 4 =>
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 =>
      refine ⟨fun j => j.val == 0, ?_⟩
      simp [pdPairM]; exact hi
    | 1 =>
      refine ⟨fun j => j.val == 1, ?_⟩
      simp [pdPairM]; exact hi
  | 5 =>
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 =>
      refine ⟨fun _ => true, ?_⟩
      simp [pdPairM]; exact hi
  | k + 6 => omega

private lemma part3 :
    IsChainComplex rM bdM ∧
    (∀ c : Fin (rM 5) → Int, bdApply bdM 4 c = (fun _ => 0)) ∧
    (∀ k : Nat, k ≤ 5 → ∀ a : Fin (rM k) → Bool,
      (∃ i, a i = true) → ∃ b : Fin (rM (5 - k)) → Bool, pdPairM k a b = true) ∧
    (∀ φ : Fin (rM 4) → Int, IsCocycleMod 2 bdM 4 φ →
      ∀ j : Fin (rM 5), bockstein 1 bdM 4 φ j = 0) ∧
    (∃ v2 : Fin (rM 2) → Bool,
      (∃ i, v2 i = true) ∧
      (∀ x : Fin (rM 3) → Bool, pdPairM 2 v2 x = sq2Deg3M x) ∧
      (∀ v2' : Fin (rM 2) → Bool,
        (∀ x : Fin (rM 3) → Bool, pdPairM 2 v2' x = sq2Deg3M x) → v2' = v2)) := by
  refine ⟨isChainComplex_M, ?_, pdPairM_nondeg, ?_, ?_⟩
  · intro c
    funext i
    simp [bdApply, bdM, sumFinInt]
  · intro φ _ j
    simp [bockstein, cobd, bdM, sumFinInt]
  · refine ⟨fun i => i.val == 0, ⟨0, rfl⟩, ?_, ?_⟩
    · intro x
      simp [pdPairM, sq2Deg3M]
    · intro v2' hv2'
      have h0 := hv2' (fun j => j.val == 0)
      have h1 := hv2' (fun j => j.val == 2)
      have h2 := hv2' (fun j => j.val == 1)
      simp [pdPairM, sq2Deg3M] at h0 h1 h2
      funext i
      rcases i with ⟨iv, ilt⟩
      match iv with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2

/-! ## Part 4: Nonzero 2^2-Bockstein β_4 on M -/

private lemma part4 :
    IsCocycleMod 4 bdM 1 cocycleU ∧
    ¬ IsCoboundaryMod 2 bdM 1 (bockstein 2 bdM 1 cocycleU) := by
  constructor
  · intro j
    rcases j with ⟨jv, jlt⟩
    match jv with
    | 0 | 1 | 2 => rfl
  · rintro ⟨ψ, hψ⟩
    have h1 := hψ ⟨1, by decide⟩
    change (1 - (0 + 0 * ψ 0 + 4 * ψ ⟨1, by decide⟩)) % 2 = 0 at h1
    omega

/-! ## Part 5: Nonzero a ∈ H^1(M; Z/2) with orientable 4-manifold PD(a) = CP^2 -/

private lemma part5 :
    IsChainComplex rCP2 bdCP2 ∧
    IsChainMap rCP2 bdCP2 rM bdM inclCP2 ∧
    IsCocycleInt bdM 1 cocycleA ∧
    IsCocycleMod 2 bdM 1 cocycleA ∧
    ¬ IsCoboundaryMod 2 bdM 0 cocycleA ∧
    (∀ j, bockstein 1 bdM 1 cocycleA j = 0) ∧
    (∀ j, cupSq1M (fun i => cocycleA i % 2 != 0) j = false) ∧
    bdApply bdCP2 3 fundCP2 = (fun _ => 0) ∧
    (∀ i : Fin (rM 4), pushforwardChain inclCP2 4 fundCP2 i = if i.val = 0 then 1 else 0) ∧
    (pdPairM 1 (fun i => cocycleA i % 2 != 0)
      (fun i => pushforwardChain inclCP2 4 fundCP2 i % 2 != 0) = true) ∧
    (∀ j : Fin (rCP2 1), pullbackCochain inclCP2 1 cocycleA j = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k i j
    simp [bdCP2, sumFinInt_zero]
  · intro k i j
    match k with
    | 0 => exact Fin.elim0 j
    | 1 =>
      rcases i with ⟨iv, ilt⟩
      match iv with
      | 0 | 1 => rfl
    | 2 => exact Fin.elim0 j
    | 3 =>
      rcases i with ⟨iv, ilt⟩
      match iv with
      | 0 | 1 | 2 => rfl
    | 4 => exact Fin.elim0 j
    | k + 5 => exact Fin.elim0 j
  · intro j
    rcases j with ⟨jv, jlt⟩
    match jv with
    | 0 | 1 | 2 => rfl
  · intro j
    rcases j with ⟨jv, jlt⟩
    match jv with
    | 0 | 1 | 2 => rfl
  · rintro ⟨ψ, hψ⟩
    have h0 := hψ 0
    change (1 - (0 + 0 * ψ 0)) % 2 = 0 at h0
    omega
  · intro j
    rcases j with ⟨jv, jlt⟩
    match jv with
    | 0 | 1 | 2 => rfl
  · intro j
    rfl
  · funext i
    exact Fin.elim0 i
  · intro i
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 | 1 => rfl
  · rfl
  · intro j
    exact Fin.elim0 j

end OMA.S_mo_309604

theorem OMA.solution : type_of% @OMA.S_mo_309604.main :=
  ⟨OMA.S_mo_309604.part1, OMA.S_mo_309604.part2, OMA.S_mo_309604.part3,
   OMA.S_mo_309604.part4, OMA.S_mo_309604.part5⟩
