import OMAStatements.S_mo_206438

namespace OMA.S_mo_206438

/-! ### Helper lemmas for `FieldData` and `GModule` -/

private lemma kf_add_left_cancel {K : Type} (KF : FieldData K) {a b c : K}
    (h : KF.add a b = KF.add a c) : b = c := by
  have h1 := congrArg (KF.add (KF.neg a)) h
  rw [← KF.add_assoc, ← KF.add_assoc, KF.add_left_neg, KF.zero_add, KF.zero_add] at h1
  exact h1

private lemma kf_add_right_neg {K : Type} (KF : FieldData K) (a : K) :
    KF.add a (KF.neg a) = KF.zero := by
  rw [KF.add_comm, KF.add_left_neg]

private lemma kf_sub_ne_zero {K : Type} (KF : FieldData K) {a b : K} (h : a ≠ b) :
    KF.add a (KF.neg b) ≠ KF.zero := by
  intro heq
  apply h
  have h1 := congrArg (fun x => KF.add x b) heq
  rw [KF.add_assoc, KF.add_left_neg, KF.add_zero, KF.zero_add] at h1
  exact h1

private lemma kf_mul_ne_zero {K : Type} (KF : FieldData K) {a b : K}
    (ha : a ≠ KF.zero) (hb : b ≠ KF.zero) : KF.mul a b ≠ KF.zero := by
  intro h
  have h1 := congrArg (fun x => KF.mul (KF.inv a) (KF.mul x (KF.inv b))) h
  rw [KF.zero_mul, KF.mul_zero, KF.mul_assoc, KF.mul_inv_cancel b hb, KF.mul_one,
    KF.mul_comm (KF.inv a) a, KF.mul_inv_cancel a ha] at h1
  exact KF.one_ne_zero h1

private lemma gmod_vadd_left_cancel {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) {u v w : V} (h : M.vadd u v = M.vadd u w) : v = w := by
  have h1 := congrArg (M.vadd (M.vneg u)) h
  rw [← M.vadd_assoc, ← M.vadd_assoc, M.vadd_left_neg, M.vzero_add, M.vzero_add] at h1
  exact h1

private lemma gmod_smul_eq_zero {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) {c : K} {v : V} (hc : c ≠ KF.zero) (h : M.smul c v = M.vzero) :
    v = M.vzero := by
  have h1 := congrArg (M.smul (KF.inv c)) h
  rw [← M.smul_assoc, KF.mul_comm (KF.inv c) c, KF.mul_inv_cancel c hc,
    M.smul_one, M.smul_zero_vec] at h1
  exact h1

private lemma gmod_smul_neg {G K V : Type} {GG : GroupData G} {KF : FieldData K}
    (M : GModule GG KF V) (c : K) (v : V) :
    M.smul (KF.neg c) v = M.vneg (M.smul c v) := by
  have h : M.vadd (M.smul (KF.neg c) v) (M.smul c v) = M.vadd (M.vneg (M.smul c v)) (M.smul c v) := by
    rw [← M.add_smul, KF.add_left_neg, M.smul_zero_scalar, M.vadd_left_neg]
  rw [M.vadd_comm _ (M.smul c v), M.vadd_comm _ (M.smul c v)] at h
  exact gmod_vadd_left_cancel M h

/-! ### Part 1: Central Character Vanishing -/

private lemma part1a {G K V₁ V₂ : Type} {GG : GroupData G} {KF : FieldData K}
    (M₁ : GModule GG KF V₁) (M₂ : GModule GG KF V₂)
    (Z : G → Prop) (χ₁ χ₂ : G → K)
    (h₁ : HasCentralCharOn M₁ Z χ₁) (h₂ : HasCentralCharOn M₂ Z χ₂)
    (hdiff : ∃ z, Z z ∧ χ₁ z ≠ χ₂ z)
    (f : GHom M₁ M₂) (v : V₁) : f.toFun v = M₂.vzero := by
  rcases hdiff with ⟨z, hz, hne⟩
  have hact : M₂.smul (χ₁ z) (f.toFun v) = M₂.smul (χ₂ z) (f.toFun v) := by
    rw [← f.map_smul, ← h₁ z hz v, f.map_act, h₂ z hz (f.toFun v)]
  have h0 : M₂.smul (KF.add (χ₁ z) (KF.neg (χ₂ z))) (f.toFun v) = M₂.vzero := by
    rw [M₂.add_smul, hact, gmod_smul_neg, M₂.vadd_comm, M₂.vadd_left_neg]
  exact gmod_smul_eq_zero M₂ (kf_sub_ne_zero KF hne) h0

/-! ### Part 3: Additive characters on `ℤ^n` and linear independence -/

private lemma natCastK_add {K : Type} (KF : FieldData K) (a b : Nat) :
    natCastK KF (a + b) = KF.add (natCastK KF a) (natCastK KF b) := by
  induction b with
  | zero => simp [natCastK, KF.add_zero]
  | succ b ih => simp [Nat.add_succ, natCastK, ih, KF.add_assoc]

private lemma kf_neg_add {K : Type} (KF : FieldData K) (a b : K) :
    KF.neg (KF.add a b) = KF.add (KF.neg a) (KF.neg b) := by
  have h : KF.add (KF.add a b) (KF.neg (KF.add a b)) =
      KF.add (KF.add a b) (KF.add (KF.neg a) (KF.neg b)) := by
    rw [kf_add_right_neg]
    rw [KF.add_assoc, ← KF.add_assoc b (KF.neg a), KF.add_comm b (KF.neg a),
      KF.add_assoc (KF.neg a), kf_add_right_neg, KF.add_zero, kf_add_right_neg]
  exact kf_add_left_cancel KF h

private lemma kf_neg_zero {K : Type} (KF : FieldData K) : KF.neg KF.zero = KF.zero := by
  have h : KF.add KF.zero (KF.neg KF.zero) = KF.add KF.zero KF.zero := by
    rw [kf_add_right_neg, KF.add_zero]
  exact kf_add_left_cancel KF h

private lemma kf_neg_neg {K : Type} (KF : FieldData K) (a : K) : KF.neg (KF.neg a) = a := by
  have h : KF.add (KF.neg a) (KF.neg (KF.neg a)) = KF.add (KF.neg a) a := by
    rw [kf_add_right_neg, KF.add_left_neg]
  exact kf_add_left_cancel KF h

private lemma intCastK_neg {K : Type} (KF : FieldData K) (a : Int) :
    intCastK KF (-a) = KF.neg (intCastK KF a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact (kf_neg_zero KF).symm
    | succ n => rfl
  | negSucc n =>
    exact (kf_neg_neg KF _).symm

private lemma intCastK_ofNat_sub {K : Type} (KF : FieldData K) (a b : Nat) :
    intCastK KF (Int.ofNat a + Int.negSucc b) =
      KF.add (natCastK KF a) (KF.neg (natCastK KF (b + 1))) := by
  cases Nat.lt_or_ge a (b + 1) with
  | inl hlt =>
    have hsub : Int.ofNat a + Int.negSucc b = Int.negSucc (b - a) := by
      have : (a : Int) + -(↑b + 1) = -(↑(b - a) + 1) := by omega
      exact this
    rw [hsub]
    dsimp only [intCastK]
    have hba : a + (b - a + 1) = b + 1 := by omega
    have h1 : KF.add (natCastK KF a) (natCastK KF (b - a + 1)) = natCastK KF (b + 1) := by
      rw [← natCastK_add, hba]
    have h2 : KF.add (natCastK KF (b + 1)) (KF.neg (natCastK KF (b - a + 1))) =
        KF.add (natCastK KF (b + 1)) (KF.add (natCastK KF a) (KF.neg (natCastK KF (b + 1)))) := by
      rw [KF.add_comm (natCastK KF a), ← KF.add_assoc, kf_add_right_neg, KF.zero_add]
      rw [← h1, KF.add_assoc, kf_add_right_neg, KF.add_zero]
    exact kf_add_left_cancel KF h2
  | inr hge =>
    have hsub : Int.ofNat a + Int.negSucc b = Int.ofNat (a - (b + 1)) := by
      have : (a : Int) + -(↑b + 1) = ↑(a - (b + 1)) := by omega
      exact this
    rw [hsub]
    dsimp only [intCastK]
    have hab : (a - (b + 1)) + (b + 1) = a := by omega
    have h1 : KF.add (natCastK KF (a - (b + 1))) (natCastK KF (b + 1)) = natCastK KF a := by
      rw [← natCastK_add, hab]
    rw [← h1, KF.add_assoc, kf_add_right_neg, KF.add_zero]

private lemma intCastK_add {K : Type} (KF : FieldData K) (a b : Int) :
    intCastK KF (a + b) = KF.add (intCastK KF a) (intCastK KF b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCastK_add KF m n
    | negSucc n => exact intCastK_ofNat_sub KF m n
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, intCastK_ofNat_sub, KF.add_comm]
      rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      dsimp only [intCastK]
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, natCastK_add, kf_neg_add]

private lemma kFinSum_zero {K : Type} (KF : FieldData K) :
    ∀ {n : Nat} (f : Fin n → K), (∀ i, f i = KF.zero) → kFinSum KF f = KF.zero
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    dsimp only [kFinSum]
    rw [kFinSum_zero KF (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _),
      hf _, KF.zero_add]

private lemma kFinSum_single {K : Type} (KF : FieldData K) :
    ∀ {n : Nat} (f : Fin n → K) (k : Fin n),
      (∀ i : Fin n, i.val ≠ k.val → f i = KF.zero) → kFinSum KF f = f k
  | 0, _, k, _ => absurd k.isLt (Nat.not_lt_zero _)
  | n + 1, f, k, hf => by
    dsimp only [kFinSum]
    cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp k.isLt) with
    | inl heq =>
      have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
      subst hk
      rw [kFinSum_zero KF _ (fun i => hf _ (Nat.ne_of_lt i.isLt)), KF.zero_add]
    | inr hlt =>
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = KF.zero := hf _ (Nat.ne_of_gt hlt)
      rw [hlast, KF.add_zero]
      exact kFinSum_single KF (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨k.val, hlt⟩ (fun i hi => hf _ hi)

/-! ### Part 4: Künneth Dimension & Euler–Poincaré Vanishing -/

private lemma binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom, ih, Nat.add_comm]

private lemma binom_gt : ∀ {n q : Nat}, n < q → binom n q = 0
  | 0, q + 1, _ => rfl
  | n + 1, q + 1, h => by
    dsimp only [binom]
    rw [binom_gt (Nat.lt_of_succ_lt_succ h), binom_gt (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self _))]

private lemma kunnethDim_zero_n (dH : Nat → Nat) (m : Nat) : kunnethDim dH 0 m = dH m := by
  unfold kunnethDim
  cases m with
  | zero => simp [natSumIncl, binom]
  | succ m =>
    have h0 : ∀ k, natSumIncl (fun q => binom 0 q * dH (m + 1 - q)) k = dH (m + 1) := by
      intro k
      induction k with
      | zero => simp [natSumIncl, binom]
      | succ k ih => simp [natSumIncl, binom, ih]
    exact h0 (m + 1)

private lemma kunnethDim_succ (dH : Nat → Nat) (n m : Nat) :
    kunnethDim dH (n + 1) (m + 1) = kunnethDim dH n (m + 1) + kunnethDim dH n m := by
  unfold kunnethDim
  have haux : ∀ k, k ≤ m →
      natSumIncl (fun q => binom (n + 1) q * dH (m + 1 - q)) (k + 1) =
      natSumIncl (fun q => binom n q * dH (m + 1 - q)) (k + 1) +
      natSumIncl (fun q => binom n q * dH (m - q)) k := by
    intro k hk
    induction k with
    | zero =>
      simp [natSumIncl, binom, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    | succ k ih =>
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      change natSumIncl (fun q => binom (n + 1) q * dH (m + 1 - q)) (k + 1) +
          binom (n + 1) (k + 1 + 1) * dH (m + 1 - (k + 1 + 1)) =
        (natSumIncl (fun q => binom n q * dH (m + 1 - q)) (k + 1) +
          binom n (k + 1 + 1) * dH (m + 1 - (k + 1 + 1))) +
        (natSumIncl (fun q => binom n q * dH (m - q)) k +
          binom n (k + 1) * dH (m - (k + 1)))
      rw [ih hk']
      have hsub : m + 1 - (k + 1 + 1) = m - (k + 1) := by omega
      dsimp only [binom]
      rw [Nat.add_mul, hsub]
      omega
  exact haux m (Nat.le_refl m)

private lemma kunnethDim_eq_zero {dH : Nat → Nat} {n D m : Nat}
    (hsupp : ∀ p, D < p → dH p = 0) (hm : D + n < m) : kunnethDim dH n m = 0 := by
  unfold kunnethDim
  have h0 : ∀ k, natSumIncl (fun q => binom n q * dH (m - q)) k = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [natSumIncl, Nat.sub_zero, hsupp m (by omega), Nat.mul_zero]
    | succ k ih =>
      dsimp only [natSumIncl]
      rw [ih, Nat.zero_add]
      cases Nat.lt_or_ge n (k + 1) with
      | inl hlt => rw [binom_gt hlt, Nat.zero_mul]
      | inr hge => rw [hsupp (m - (k + 1)) (by omega), Nat.mul_zero]
  exact h0 m

private lemma natSumIncl_kunneth_succ (dH : Nat → Nat) (n K : Nat) :
    natSumIncl (fun m => kunnethDim dH (n + 1) m) (K + 1) =
    natSumIncl (fun m => kunnethDim dH n m) (K + 1) +
    natSumIncl (fun m => kunnethDim dH n m) K := by
  induction K with
  | zero =>
    dsimp only [natSumIncl]
    rw [kunnethDim_succ]
    have h0 : kunnethDim dH (n + 1) 0 = kunnethDim dH n 0 := by simp [kunnethDim, natSumIncl, binom]
    rw [h0]
    omega
  | succ K ih =>
    change natSumIncl (fun m => kunnethDim dH (n + 1) m) (K + 1) + kunnethDim dH (n + 1) (K + 1 + 1) =
      (natSumIncl (fun m => kunnethDim dH n m) (K + 1) + kunnethDim dH n (K + 1 + 1)) +
      (natSumIncl (fun m => kunnethDim dH n m) K + kunnethDim dH n (K + 1))
    rw [ih, kunnethDim_succ]
    omega

private lemma altSign_succ (m : Nat) : altSign (m + 1) = -altSign m := by
  unfold altSign
  cases Nat.mod_two_eq_zero_or_one m with
  | inl h =>
    have h1 : (m + 1) % 2 = 1 := by omega
    simp [h, h1]
  | inr h =>
    have h1 : (m + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma intAltSum_kunneth_succ (dH : Nat → Nat) (n K : Nat) :
    intAltSum (fun m => kunnethDim dH (n + 1) m) (K + 1) =
    altSign (K + 1) * (kunnethDim dH n (K + 1) : Int) := by
  induction K with
  | zero =>
    dsimp only [intAltSum]
    rw [kunnethDim_succ]
    have h0 : kunnethDim dH (n + 1) 0 = kunnethDim dH n 0 := by simp [kunnethDim, natSumIncl, binom]
    rw [h0]
    have h1 : altSign 1 = -1 := rfl
    rw [h1, Int.natCast_add]
    omega
  | succ K ih =>
    change intAltSum (fun m => kunnethDim dH (n + 1) m) (K + 1) +
        altSign (K + 1 + 1) * (kunnethDim dH (n + 1) (K + 1 + 1) : Int) =
      altSign (K + 1 + 1) * (kunnethDim dH n (K + 1 + 1) : Int)
    rw [ih, kunnethDim_succ, Int.natCast_add, altSign_succ (K + 1)]
    have h : altSign (K + 1) * (kunnethDim dH n (K + 1) : Int) +
        -altSign (K + 1) * ((kunnethDim dH n (K + 2) : Int) + (kunnethDim dH n (K + 1) : Int)) =
        -altSign (K + 1) * (kunnethDim dH n (K + 2) : Int) := by
      rw [Int.mul_add, Int.neg_mul, Int.neg_mul]
      omega
    exact h

end OMA.S_mo_206438

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_206438.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- (1a) Hom_G vanishing
    intro G K V₁ V₂ GG KF M₁ M₂ Z χ₁ χ₂ h₁ h₂ hdiff f v
    exact OMA.S_mo_206438.part1a M₁ M₂ Z χ₁ χ₂ h₁ h₂ hdiff f v
  · -- (1b) Ext^i_G cochain vanishing
    intro G K V₂ GG KF P M₂ Z χ₁ χ₂ h₁ h₂ hdiff i f x
    exact OMA.S_mo_206438.part1a (P.mod i) M₂ Z χ₁ χ₂ (h₁ i) h₂ hdiff f x
  · -- (2a) Twist central character
    intro G K V GG KF M η Z χ hM z hz v
    change M.smul (η.toFun z) (M.act z v) = M.smul (KF.mul (η.toFun z) (χ z)) v
    rw [hM z hz v, M.smul_assoc]
  · -- (2b) Twist bijection
    intro G K V₁ V₂ GG KF M₁ M₂ η
    exact ⟨fun f => by cases f; rfl, fun g => by cases g; rfl⟩
  · -- (3a) Exactness of Jordan extension
    intro G K V GG KF M φ
    exact ⟨fun _ => rfl, fun _ _ h => congrArg Prod.fst h, fun v => ⟨(M.vzero, v), rfl⟩⟩
  · -- (3b) Jordan extension in R_chi iff phi|_Z = 0
    intro G K V GG KF M φ Z χ hM hχne ⟨v, hv⟩
    constructor
    · intro hJ z hz
      have hact := congrArg Prod.fst (hJ z hz (M.vzero, v))
      dsimp only [OMA.S_mo_206438.jordanExt] at hact
      have h0 : M.act z M.vzero = M.vzero := by
        have h1 := M.act_smul z KF.zero M.vzero
        rw [M.smul_zero_scalar, M.smul_zero_scalar] at h1
        exact h1
      rw [h0, M.vzero_add, M.smul_zero_vec, hM z hz v, ← M.smul_assoc] at hact
      cases Classical.em (φ.toFun z = KF.zero) with
      | inl h => exact h
      | inr hne =>
        exact absurd (OMA.S_mo_206438.gmod_smul_eq_zero M
          (OMA.S_mo_206438.kf_mul_ne_zero KF hne (hχne z hz)) hact) hv
    · intro hφ z hz ⟨v₁, v₂⟩
      dsimp only [OMA.S_mo_206438.jordanExt]
      rw [hφ z hz, M.smul_zero_scalar, M.vadd_zero, hM z hz v₁, hM z hz v₂]
  · -- (3c) Non-splitting
    intro G K V GG KF M φ Z χ hM ⟨v, hv⟩ ⟨z, hz, hχne, hφne⟩ ⟨s, hs⟩
    have hact := congrArg Prod.fst (s.map_act z v)
    have hsv : (s.toFun v).2 = v := hs v
    rw [hM z hz v, s.map_smul] at hact
    dsimp only [OMA.S_mo_206438.jordanExt] at hact
    rw [hsv, hM z hz (s.toFun v).1, hM z hz v, ← M.smul_assoc] at hact
    have h0 : M.smul (KF.mul (φ.toFun z) (χ z)) v = M.vzero := by
      have h1 : M.vadd (M.smul (χ z) (s.toFun v).1) M.vzero =
          M.vadd (M.smul (χ z) (s.toFun v).1) (M.smul (KF.mul (φ.toFun z) (χ z)) v) := by
        rw [M.vadd_zero]; exact hact
      exact (OMA.S_mo_206438.gmod_vadd_left_cancel M h1).symm
    exact hv (OMA.S_mo_206438.gmod_smul_eq_zero M
      (OMA.S_mo_206438.kf_mul_ne_zero KF hφne hχne) h0)
  · -- (3d) Coordinate characters on Z^n and linear independence
    intro K KF n
    refine ⟨fun j => ⟨rfl, fun a b => OMA.S_mo_206438.intCastK_add KF (a j) (b j), fun k => ?_⟩, ?_⟩
    · dsimp only [OMA.S_mo_206438.znCoordChar, OMA.S_mo_206438.znBasis]
      cases Classical.em (j.val = k.val) with
      | inl h => simp [h, OMA.S_mo_206438.intCastK, OMA.S_mo_206438.natCastK, KF.zero_add]
      | inr h => simp [h, OMA.S_mo_206438.intCastK, OMA.S_mo_206438.natCastK]
    · intro c hc j
      have h := hc (OMA.S_mo_206438.znBasis j)
      have hsingle := OMA.S_mo_206438.kFinSum_single KF
        (fun i : Fin n => KF.mul (c i) (OMA.S_mo_206438.znCoordChar KF i (OMA.S_mo_206438.znBasis j)))
        j (fun i hi => by
          dsimp only [OMA.S_mo_206438.znCoordChar, OMA.S_mo_206438.znBasis]
          simp [hi, OMA.S_mo_206438.intCastK, OMA.S_mo_206438.natCastK, KF.mul_zero])
      rw [hsingle] at h
      dsimp only [OMA.S_mo_206438.znCoordChar, OMA.S_mo_206438.znBasis] at h
      simp only [ite_true, OMA.S_mo_206438.intCastK, OMA.S_mo_206438.natCastK,
        KF.zero_add, KF.mul_one] at h
      exact h
  · -- (4a) Degree 0
    intro dH n
    simp [OMA.S_mo_206438.kunnethDim, OMA.S_mo_206438.natSumIncl, OMA.S_mo_206438.binom]
  · -- (4b) Degree 1
    intro dH n
    simp [OMA.S_mo_206438.kunnethDim, OMA.S_mo_206438.natSumIncl, OMA.S_mo_206438.binom,
      OMA.S_mo_206438.binom_one]
  · -- (4c) Total Betti sum
    intro dH n D hsupp
    induction n with
    | zero =>
      simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul]
      have heq : ∀ k, OMA.S_mo_206438.natSumIncl (fun m => OMA.S_mo_206438.kunnethDim dH 0 m) k =
          OMA.S_mo_206438.natSumIncl dH k := by
        intro k
        induction k with
        | zero => exact OMA.S_mo_206438.kunnethDim_zero_n dH 0
        | succ k ih =>
          dsimp only [OMA.S_mo_206438.natSumIncl]
          rw [ih, OMA.S_mo_206438.kunnethDim_zero_n]
      exact heq D
    | succ n ih =>
      rw [← Nat.add_assoc, OMA.S_mo_206438.natSumIncl_kunneth_succ]
      dsimp only [OMA.S_mo_206438.natSumIncl]
      rw [OMA.S_mo_206438.kunnethDim_eq_zero hsupp (Nat.lt_succ_self (D + n)), Nat.add_zero, ih]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
      omega
  · -- (4d) Euler-Poincaré vanishing
    intro dH n D hn hsupp
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ n =>
      rw [← Nat.add_assoc, OMA.S_mo_206438.intAltSum_kunneth_succ,
        OMA.S_mo_206438.kunnethDim_eq_zero hsupp (Nat.lt_succ_self (D + n))]
      simp
