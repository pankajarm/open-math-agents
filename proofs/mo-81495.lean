import OMAStatements.S_mo_81495
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_81495

private def chebSeq (t : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => t * chebSeq t (n + 1) - chebSeq t n

private lemma mat2PowInt_cartanCox (a b : Int) (n : Nat) :
    mat2PowInt (cartanCoxInt a b) (n + 1) =
      ⟨chebSeq (a * b - 2) (n + 1) * (a * b - 1) - chebSeq (a * b - 2) n,
       chebSeq (a * b - 2) (n + 1) * a,
       -(chebSeq (a * b - 2) (n + 1) * b),
       -chebSeq (a * b - 2) (n + 1) - chebSeq (a * b - 2) n⟩ := by
  induction n with
  | zero =>
    simp only [mat2PowInt, mat2MulInt, mat2OneInt, cartanCoxInt, cartanS1Int, cartanS2Int,
               chebSeq, Mat2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  | succ n ih =>
    change mat2MulInt (mat2PowInt (cartanCoxInt a b) (n + 1)) (cartanCoxInt a b) = _
    rw [ih]
    simp only [mat2MulInt, cartanCoxInt, cartanS1Int, cartanS2Int,
               chebSeq, Mat2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩

private lemma chebSeq_ge_two (t : Int) (ht : 2 ≤ t) (n : Nat) :
    chebSeq t n + 1 ≤ chebSeq t (n + 1) ∧ (n : Int) ≤ chebSeq t n := by
  induction n with
  | zero => simp [chebSeq]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    simp only [chebSeq, Nat.cast_succ]
    refine ⟨?_, ?_⟩
    · nlinarith
    · linarith

private lemma chebSeq_neg_three_pos (t : Int) (ht : t ≤ -3) (m : Nat) :
    (if m % 2 = 0 then -chebSeq t m else chebSeq t m) + 1 ≤
    (if (m + 1) % 2 = 0 then -chebSeq t (m + 1) else chebSeq t (m + 1)) ∧
    (m : Int) ≤ (if m % 2 = 0 then -chebSeq t m else chebSeq t m) := by
  induction m with
  | zero => simp [chebSeq]
  | succ m ihm =>
    rcases ihm with ⟨ih1, ih2⟩
    simp only [chebSeq, Nat.cast_succ]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 = 1 := by omega
      have hm2 : (m + 2) % 2 = 0 := by omega
      simp [hm, hm1, hm2] at ih1 ih2 ⊢
      refine ⟨by nlinarith, by linarith⟩
    · have hm1 : m % 2 = 1 := by omega
      have hm2 : (m + 1) % 2 = 0 := by omega
      have hm3 : (m + 2) % 2 = 1 := by omega
      simp [hm1, hm2, hm3] at ih1 ih2 ⊢
      refine ⟨by nlinarith, by linarith⟩

private lemma chebSeq_neg_two (n : Nat) :
    chebSeq (-2) n = if n % 2 = 0 then -(n : Int) else (n : Int) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [chebSeq]
    | 1 => simp [chebSeq]
    | n + 2 =>
      simp only [chebSeq]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      by_cases hn : n % 2 = 0
      · have h1 : (n + 1) % 2 = 1 := by omega
        have h2 : (n + 2) % 2 = 0 := by omega
        simp [hn, h1, h2]
        ring
      · have h1 : n % 2 = 1 := by omega
        have h2 : (n + 1) % 2 = 0 := by omega
        have h3 : (n + 2) % 2 = 1 := by omega
        simp [h1, h2, h3]
        ring

private lemma part1 :
    (∀ a b : Int,
      mat2PowInt (cartanS1Int a) 2 = mat2OneInt ∧
      mat2PowInt (cartanS2Int b) 2 = mat2OneInt ∧
      mat2TrInt (cartanCoxInt a b) = a * b - 2 ∧
      mat2DetInt (cartanCoxInt a b) = 1) ∧
    (∀ a b : Int, (a = 0 ↔ b = 0) →
      (a * b = 0 → mat2PowInt (cartanCoxInt a b) 2 = mat2OneInt) ∧
      (a * b = 1 → mat2PowInt (cartanCoxInt a b) 3 = mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt) ∧
      (a * b = 2 → mat2PowInt (cartanCoxInt a b) 4 = mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt) ∧
      (a * b = 3 → mat2PowInt (cartanCoxInt a b) 6 = mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 4 ≠ mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 5 ≠ mat2OneInt)) ∧
    (∀ a b : Int, a * b ≠ 0 → a * b ≠ 1 → a * b ≠ 2 → a * b ≠ 3 →
      ∀ n : Nat, 1 ≤ n → mat2PowInt (cartanCoxInt a b) n ≠ mat2OneInt) ∧
    (∀ a b : Int, ∀ m : Nat, 1 ≤ m →
      cartanCoxInt a b ≠ mat2OneInt →
      mat2PowInt (cartanCoxInt a b) m = mat2OneInt →
      (∀ k : Nat, 1 ≤ k → k < m → mat2PowInt (cartanCoxInt a b) k ≠ mat2OneInt) →
      m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) ∧
    (∀ p q : Int, q ≠ 0 → p * p - 3 * p * q + q * q ≠ 0) := by
  have h1b : ∀ a b : Int, (a = 0 ↔ b = 0) →
      (a * b = 0 → mat2PowInt (cartanCoxInt a b) 2 = mat2OneInt) ∧
      (a * b = 1 → mat2PowInt (cartanCoxInt a b) 3 = mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt) ∧
      (a * b = 2 → mat2PowInt (cartanCoxInt a b) 4 = mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt) ∧
      (a * b = 3 → mat2PowInt (cartanCoxInt a b) 6 = mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 2 ≠ mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 3 ≠ mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 4 ≠ mat2OneInt ∧
                    mat2PowInt (cartanCoxInt a b) 5 ≠ mat2OneInt) := by
    intro a b hab0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hab
      have ha0 : a = 0 := by rcases mul_eq_zero.mp hab with ha | hb; exact ha; exact hab0.mpr hb
      have hb0 : b = 0 := hab0.mp ha0
      subst ha0; subst hb0; decide
    · intro hab
      refine ⟨?_, ?_⟩
      · rw [mat2PowInt_cartanCox a b 2, hab]; simp [chebSeq, mat2OneInt]
      · intro h; rw [mat2PowInt_cartanCox a b 1, hab] at h; simp [chebSeq, mat2OneInt] at h
    · intro hab
      refine ⟨?_, ?_, ?_⟩
      · rw [mat2PowInt_cartanCox a b 3, hab]; simp [chebSeq, mat2OneInt]
      · intro h; rw [mat2PowInt_cartanCox a b 1, hab] at h; simp [chebSeq, mat2OneInt] at h
      · intro h; rw [mat2PowInt_cartanCox a b 2, hab] at h; simp [chebSeq, mat2OneInt] at h
    · intro hab
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [mat2PowInt_cartanCox a b 5, hab]; simp [chebSeq, mat2OneInt]
      · intro h; rw [mat2PowInt_cartanCox a b 1, hab] at h; simp [chebSeq, mat2OneInt] at h
      · intro h; rw [mat2PowInt_cartanCox a b 2, hab] at h; simp [chebSeq, mat2OneInt] at h
      · intro h; rw [mat2PowInt_cartanCox a b 3, hab] at h; simp [chebSeq, mat2OneInt] at h
      · intro h; rw [mat2PowInt_cartanCox a b 4, hab] at h; simp [chebSeq, mat2OneInt] at h
  have h1c : ∀ a b : Int, a * b ≠ 0 → a * b ≠ 1 → a * b ≠ 2 → a * b ≠ 3 →
      ∀ n : Nat, 1 ≤ n → mat2PowInt (cartanCoxInt a b) n ≠ mat2OneInt := by
    intro a b h0 h1 h2 h3 n hn hpow
    cases n with
    | zero => omega
    | succ m =>
      rw [mat2PowInt_cartanCox a b m] at hpow
      simp only [mat2OneInt, Mat2.mk.injEq] at hpow
      rcases hpow with ⟨h11, _, _, h22⟩
      by_cases hge : 4 ≤ a * b
      · have hc := chebSeq_ge_two (a * b - 2) (by omega) m
        nlinarith
      · have hle : a * b ≤ -1 := by omega
        have hc := chebSeq_neg_three_pos (a * b - 2) (by omega) m
        by_cases hm : m % 2 = 0
        · have hm1 : (m + 1) % 2 = 1 := by omega
          simp [hm, hm1] at hc
          nlinarith
        · have hm1 : m % 2 = 1 := by omega
          have hm2 : (m + 1) % 2 = 0 := by omega
          simp [hm1, hm2] at hc
          nlinarith
  refine ⟨?_, h1b, h1c, ?_, ?_⟩
  · intro a b
    simp only [mat2PowInt, mat2MulInt, mat2OneInt, mat2TrInt, mat2DetInt,
               cartanCoxInt, cartanS1Int, cartanS2Int, Mat2.mk.injEq]
    refine ⟨⟨by ring, by ring, by ring, by ring⟩,
            ⟨by ring, by ring, by ring, by ring⟩, by ring, by ring⟩
  · intro a b m hm hne1 hpow hmin
    by_cases h0 : a * b = 0
    · cases m with
      | zero => omega
      | succ k =>
        have hpow' := hpow
        rw [mat2PowInt_cartanCox a b k, h0] at hpow'
        simp only [mat2OneInt, Mat2.mk.injEq] at hpow'
        rcases hpow' with ⟨_, ha_eq, hb_eq, _⟩
        have hck : chebSeq (-2) (k + 1) ≠ 0 := by
          rw [chebSeq_neg_two]; split_ifs <;> omega
        have ha0 : a = 0 := by
          rcases mul_eq_zero.mp ha_eq with hc | ha
          · exact absurd hc hck
          · exact ha
        have hb0 : b = 0 := by
          have : chebSeq (-2) (k + 1) * b = 0 := neg_eq_zero.mp hb_eq
          rcases mul_eq_zero.mp this with hc | hb
          · exact absurd hc hck
          · exact hb
        have h2 := (h1b a b (by simp [ha0, hb0])).1 h0
        have hm_le : k + 1 ≤ 2 := by
          by_contra hgt
          exact hmin 2 (by omega) (by omega) h2
        have hm_ne1 : k + 1 ≠ 1 := by
          intro h1
          have : mat2PowInt (cartanCoxInt a b) 1 = cartanCoxInt a b := by
            simp [mat2PowInt, mat2MulInt, mat2OneInt]
          rw [h1, this] at hpow
          exact hne1 hpow
        omega
    · have hpow1 : mat2PowInt (cartanCoxInt a b) 1 = cartanCoxInt a b := by
        simp [mat2PowInt, mat2MulInt, mat2OneInt]
      by_cases h1 : a * b = 1
      · have hab0 : a = 0 ↔ b = 0 := by constructor <;> intro h <;> rw [h] at h1 <;> simp at h1
        have ⟨h3, h2ne⟩ := (h1b a b hab0).2.1 h1
        have hm_le : m ≤ 3 := by by_contra hgt; exact hmin 3 (by omega) (by omega) h3
        have hm_ne1 : m ≠ 1 := by intro h; rw [h, hpow1] at hpow; exact hne1 hpow
        have hm_ne2 : m ≠ 2 := by intro h; rw [h] at hpow; exact h2ne hpow
        omega
      · by_cases h2 : a * b = 2
        · have hab0 : a = 0 ↔ b = 0 := by constructor <;> intro h <;> rw [h] at h2 <;> simp at h2
          have ⟨h4, h2ne, h3ne⟩ := (h1b a b hab0).2.2.1 h2
          have hm_le : m ≤ 4 := by by_contra hgt; exact hmin 4 (by omega) (by omega) h4
          have hm_ne1 : m ≠ 1 := by intro h; rw [h, hpow1] at hpow; exact hne1 hpow
          have hm_ne2 : m ≠ 2 := by intro h; rw [h] at hpow; exact h2ne hpow
          have hm_ne3 : m ≠ 3 := by intro h; rw [h] at hpow; exact h3ne hpow
          omega
        · by_cases h3 : a * b = 3
          · have hab0 : a = 0 ↔ b = 0 := by constructor <;> intro h <;> rw [h] at h3 <;> simp at h3
            have ⟨h6, h2ne, h3ne, h4ne, h5ne⟩ := (h1b a b hab0).2.2.2 h3
            have hm_le : m ≤ 6 := by by_contra hgt; exact hmin 6 (by omega) (by omega) h6
            have hm_ne1 : m ≠ 1 := by intro h; rw [h, hpow1] at hpow; exact hne1 hpow
            have hm_ne2 : m ≠ 2 := by intro h; rw [h] at hpow; exact h2ne hpow
            have hm_ne3 : m ≠ 3 := by intro h; rw [h] at hpow; exact h3ne hpow
            have hm_ne4 : m ≠ 4 := by intro h; rw [h] at hpow; exact h4ne hpow
            have hm_ne5 : m ≠ 5 := by intro h; rw [h] at hpow; exact h5ne hpow
            omega
          · exact absurd hpow (h1c a b h0 h1 h2 h3 m hm)
  · -- Infinite descent on q.natAbs for (2p - 3q)^2 = 5 q^2
    have hdesc : ∀ (n : Nat) (p q : Int), q.natAbs = n → q ≠ 0 → p * p - 3 * p * q + q * q ≠ 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro p q hqabs hq0 heq
        have hsq : (2 * p - 3 * q) * (2 * p - 3 * q) = 5 * (q * q) := by linarith
        set x := 2 * p - 3 * q
        have hx5 : x % 5 = 0 := by
          have hm : (x * x) % 5 = 0 := by rw [hsq]; omega
          have hxr : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
          have hmul : (x * x) % 5 = ((x % 5) * (x % 5)) % 5 := by simp [Int.mul_emod]
          rw [hmul] at hm
          rcases hxr with h | h | h | h | h <;> rw [h] at hm <;> omega
        let x' := x / 5
        have hx_eq : x = 5 * x' := by omega
        have hq5 : q % 5 = 0 := by
          have hqsq : q * q = 5 * (x' * x') := by rw [hx_eq] at hsq; linarith
          have hm : (q * q) % 5 = 0 := by rw [hqsq]; omega
          have hqr : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
          have hmul : (q * q) % 5 = ((q % 5) * (q % 5)) % 5 := by simp [Int.mul_emod]
          rw [hmul] at hm
          rcases hqr with h | h | h | h | h <;> rw [h] at hm <;> omega
        have hp5 : p % 5 = 0 := by omega
        let p' := p / 5
        let q' := q / 5
        have hp_eq : p = 5 * p' := by omega
        have hq_eq : q = 5 * q' := by omega
        have hq'0 : q' ≠ 0 := by omega
        have hq'lt : q'.natAbs < n := by omega
        have heq' : p' * p' - 3 * p' * q' + q' * q' = 0 := by rw [hp_eq, hq_eq] at heq; linarith
        exact ih q'.natAbs hq'lt p' q' rfl hq'0 heq'
    intro p q hq0
    exact hdesc q.natAbs p q rfl hq0

private lemma part2 :
    mat2PowZPhi i25S1 2 = mat2OneZPhi ∧
    mat2PowZPhi i25S2 2 = mat2OneZPhi ∧
    mat2PowZPhi i25Cox 5 = mat2OneZPhi ∧
    mat2PowZPhi i25Cox 1 ≠ mat2OneZPhi ∧
    mat2PowZPhi i25Cox 2 ≠ mat2OneZPhi ∧
    mat2PowZPhi i25Cox 3 ≠ mat2OneZPhi ∧
    mat2PowZPhi i25Cox 4 ≠ mat2OneZPhi := by
  decide

private lemma part3 :
    d5Elems.length = 10 ∧
    (∀ x : D5, x ∈ d5Elems) ∧
    d5Mul d5S d5S = d5One ∧
    d5Mul d5R (d5Mul d5R (d5Mul d5R (d5Mul d5R d5R))) = d5One ∧
    d5Mul d5S (d5Mul d5R d5S) = d5Inv d5R ∧
    (∀ g x : D5,
      chiTriv (d5Mul (d5Mul g x) (d5Inv g)) = chiTriv x ∧
      chiSign (d5Mul (d5Mul g x) (d5Inv g)) = chiSign x ∧
      chiR1 (d5Mul (d5Mul g x) (d5Inv g)) = chiR1 x ∧
      chiR2 (d5Mul (d5Mul g x) (d5Inv g)) = chiR2 x) ∧
    (d5Inner chiTriv chiTriv = zphiOfInt 10 ∧ d5Inner chiSign chiSign = zphiOfInt 10 ∧
     d5Inner chiR1 chiR1 = zphiOfInt 10 ∧ d5Inner chiR2 chiR2 = zphiOfInt 10 ∧
     d5Inner chiTriv chiSign = zphiZero ∧ d5Inner chiTriv chiR1 = zphiZero ∧
     d5Inner chiTriv chiR2 = zphiZero ∧ d5Inner chiSign chiR1 = zphiZero ∧
     d5Inner chiSign chiR2 = zphiZero ∧ d5Inner chiR1 chiR2 = zphiZero) ∧
    (∀ x : D5,
      zphiMul (chiR1 x) (chiR1 x) = zphiAdd (zphiAdd (chiTriv x) (chiSign x)) (chiR2 x) ∧
      zphiMul (chiR2 x) (chiR2 x) = zphiAdd (zphiAdd (chiTriv x) (chiSign x)) (chiR1 x) ∧
      zphiMul (chiR1 x) (chiR2 x) = zphiAdd (chiR1 x) (chiR2 x)) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, ?_, by decide, ?_⟩
  · rintro ⟨r, b⟩
    fin_cases r <;> cases b <;> decide
  · rintro ⟨rg, bg⟩ ⟨rx, bx⟩
    fin_cases rg <;> cases bg <;> fin_cases rx <;> cases bx <;> decide
  · rintro ⟨r, b⟩
    fin_cases r <;> cases b <;> decide

private lemma part4 :
    chebU zphiPhi 0 = zphiOne ∧
    chebU zphiPhi 1 = zphiPhi ∧
    chebU zphiPhi 2 = zphiPhi ∧
    chebU zphiPhi 3 = zphiOne ∧
    chebU zphiPhi 4 = zphiZero ∧
    (∀ x y : FibRing,
      fibQDim (fibAdd x y) = zphiAdd (fibQDim x) (fibQDim y) ∧
      fibQDim (fibMul x y) = zphiMul (fibQDim x) (fibQDim y) ∧
      fibMul x y = fibMul y x) ∧
    (∀ x y z : FibRing, fibMul (fibMul x y) z = fibMul x (fibMul y z)) ∧
    mat2MulZPhi fibSMatrix fibSMatrix =
      ⟨zphiAdd zphiOne (zphiMul zphiPhi zphiPhi), zphiZero,
       zphiZero, zphiAdd zphiOne (zphiMul zphiPhi zphiPhi)⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [fibQDim, fibAdd, fibMul, zphiAdd, zphiMul, FibRing.mk.injEq]
    exact ⟨trivial, trivial, ⟨by ring, by ring⟩⟩
  · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
    simp only [fibMul, FibRing.mk.injEq]
    exact ⟨by ring, by ring⟩

end OMA.S_mo_81495

theorem OMA.solution : type_of% @OMA.S_mo_81495.main :=
  ⟨OMA.S_mo_81495.part1,
   OMA.S_mo_81495.part2,
   OMA.S_mo_81495.part3,
   OMA.S_mo_81495.part4⟩
