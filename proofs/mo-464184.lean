import OMAStatements.S_mo_464184

namespace OMA_mo_464184

open OMA.S_mo_464184

-- ============================================================================
-- Helper lemmas for sumFin, sumStrictPairs, countHit
-- ============================================================================

private lemma sumFin_zero {n : Nat} (f : Fin n → Int) (h : ∀ i, f i = 0) :
    sumFin f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFin, h (Fin.last n), Int.add_zero]
    exact ih (fun i => f i.castSucc) (fun i => h i.castSucc)

private lemma sumFin_const (n : Nat) (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

private lemma sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private lemma sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have hfun : f = g := funext h
  rw [hfun]

private lemma sumFin_hit_one {n : Nat} (hit : Fin n → Bool) :
    sumFin (fun i => if hit i then (1 : Int) else 0) = (countHit hit : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, countHit, ih (fun i => hit i.castSucc)]
    cases hit (Fin.last n) <;> simp

private lemma sumStrictPairs_zero {n : Nat} (M : Fin n → Fin n → Int) (h : ∀ i j, M i j = 0) :
    sumStrictPairs M = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumStrictPairs]
    rw [ih (fun i j => M i.castSucc j.castSucc) (fun i j => h _ _),
      sumFin_zero _ (fun i => h _ _)]
    rfl

private lemma sumStrictPairs_congr {n : Nat} {M N : Fin n → Fin n → Int}
    (h : ∀ i j, i.val < j.val → M i j = N i j) :
    sumStrictPairs M = sumStrictPairs N := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumStrictPairs]
    rw [ih (fun i j hij => h i.castSucc j.castSucc hij),
      sumFin_congr (fun i => h i.castSucc (Fin.last n) i.isLt)]

private lemma sumStrictPairs_sub {n : Nat} (M N : Fin n → Fin n → Int) :
    sumStrictPairs (fun i j => M i j - N i j) = sumStrictPairs M - sumStrictPairs N := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumStrictPairs, ih (fun i j => M i.castSucc j.castSucc)
      (fun i j => N i.castSucc j.castSucc), sumFin_sub]
    omega

private lemma two_mul_sumStrictPairs_hit {n : Nat} (hit : Fin n → Bool) :
    2 * sumStrictPairs (fun i j => if hit i && hit j then (1 : Int) else 0) =
      (countHit hit : Int) * ((countHit hit : Int) - 1) := by
  induction n with
  | zero => simp [sumStrictPairs, countHit]
  | succ n ih =>
    simp only [sumStrictPairs, countHit]
    have h1 := ih (fun i => hit i.castSucc)
    cases hlast : hit (Fin.last n)
    · have h0 : sumFin (fun i : Fin n => if (hit i.castSucc && false) = true then (1 : Int) else 0) = 0 :=
        sumFin_zero _ (fun i => by simp)
      simp only [Bool.and_false, Bool.false_eq_true, ite_false]
      rw [sumFin_zero _ (fun _ => rfl), Int.add_zero]
      simpa using h1
    · simp only [Bool.and_true, ite_true]
      rw [sumFin_hit_one (fun i => hit i.castSucc)]
      have hc : ((countHit (fun i => hit i.castSucc) + 1 : Nat) : Int) =
          (countHit (fun i => hit i.castSucc) : Int) + 1 := by omega
      rw [hc]
      have hmul : 2 * (sumStrictPairs (fun i j : Fin n =>
            if (hit i.castSucc && hit j.castSucc) = true then (1 : Int) else 0) +
          (countHit (fun i => hit i.castSucc) : Int)) =
          2 * sumStrictPairs (fun i j : Fin n =>
            if (hit i.castSucc && hit j.castSucc) = true then (1 : Int) else 0) +
          2 * (countHit (fun i => hit i.castSucc) : Int) := by omega
      rw [hmul, h1]
      let k : Int := (countHit (fun i => hit i.castSucc) : Int)
      change k * (k - 1) + 2 * k = (k + 1) * (k + 1 - 1)
      rw [Int.mul_sub, Int.add_sub_cancel, Int.add_mul, Int.one_mul]
      omega

private lemma countHit_const_true (d : Nat) : countHit (fun _ : Fin d => true) = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [countHit, ih]

private lemma two_mul_sumStrictPairs_const_one (d : Nat) :
    2 * sumStrictPairs (fun i j : Fin d => if i = j then (0 : Int) else 1) =
      (d : Int) * ((d : Int) - 1) := by
  have h1 : sumStrictPairs (fun i j : Fin d => if i = j then (0 : Int) else 1) =
      sumStrictPairs (fun (_ _ : Fin d) => if (true && true) = true then (1 : Int) else 0) := by
    apply sumStrictPairs_congr
    intro i j hij
    have hne : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
    simp [hne]
  rw [h1]
  have h2 := two_mul_sumStrictPairs_hit (fun _ : Fin d => true)
  rw [countHit_const_true d] at h2
  exact h2

-- ============================================================================
-- Part 1: Elliptic cusp compactification criterion
-- ============================================================================

private lemma part1 (P : SncLogSurface) (hP : isEllipticCuspCompactification P) :
    logC2 P = P.c2 ∧
    logC1Sq P = P.kSq - sumFin P.selfInt ∧
    (logBMYDeficit P = 0 ↔ 3 * P.c2 = P.kSq - sumFin P.selfInt) := by
  have hsum_e : sumFin (compEuler2gMinus2 P) = 0 := sumFin_zero _ hP.1
  have hsum_p : sumStrictPairs P.pairInt = 0 := sumStrictPairs_zero _ hP.2
  have hkDot : sumFin P.kDot = -sumFin P.selfInt := by
    have h0 : sumFin P.kDot + sumFin P.selfInt = 0 := by
      rw [← sumFin_add]
      exact hsum_e
    omega
  have hc2 : logC2 P = P.c2 := by
    simp only [logC2, hsum_e, hsum_p]; omega
  have hc1 : logC1Sq P = P.kSq - sumFin P.selfInt := by
    simp only [logC1Sq, kDotD, dSq, hkDot, hsum_p]; omega
  refine ⟨hc2, hc1, ?_⟩
  simp only [logBMYDeficit, hc2, hc1]
  omega

-- ============================================================================
-- Part 2: Logarithmic blow-up transformation laws
-- ============================================================================

private lemma part2 (P : SncLogSurface) (hit : Fin P.numComp → Bool)
    (hpair : ∀ i j, i ≠ j → hit i = true → hit j = true → 1 ≤ P.pairInt i j) :
    logC1Sq (blowUpLog P hit hpair) = logC1Sq P - ((countHit hit : Int) - 2) ^ 2 ∧
    2 * logC2 (blowUpLog P hit hpair) =
      2 * logC2 P - ((countHit hit : Int) - 1) * ((countHit hit : Int) - 2) ∧
    (countHit hit ≤ 2 →
      logBMYDeficit P ≤ logBMYDeficit (blowUpLog P hit hpair) ∧
      (logBMYDeficit (blowUpLog P hit hpair) = logBMYDeficit P ↔ countHit hit = 2)) := by
  let k : Int := (countHit hit : Int)
  have hkDot : kDotD (blowUpLog P hit hpair) = kDotD P + k - 1 := by
    unfold kDotD blowUpLog
    simp only [sumFin, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hsplit : sumFin (fun i : Fin P.numComp => if hit i = true then P.kDot i + 1 else P.kDot i) =
        sumFin (fun i : Fin P.numComp => P.kDot i + (if hit i = true then 1 else 0)) := by
      apply sumFin_congr; intro i; cases hit i <;> simp
    rw [hsplit, sumFin_add, sumFin_hit_one]
    omega
  have hself : sumFin (blowUpLog P hit hpair).selfInt = sumFin P.selfInt - k - 1 := by
    unfold blowUpLog
    simp only [sumFin, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hsplit : sumFin (fun i : Fin P.numComp => if hit i = true then P.selfInt i - 1 else P.selfInt i) =
        sumFin (fun i : Fin P.numComp => P.selfInt i - (if hit i = true then 1 else 0)) := by
      apply sumFin_congr; intro i; cases hit i <;> simp
    rw [hsplit, sumFin_sub, sumFin_hit_one]
    omega
  have hpair_sum : 2 * sumStrictPairs (blowUpLog P hit hpair).pairInt =
      2 * sumStrictPairs P.pairInt - k * (k - 1) + 2 * k := by
    unfold blowUpLog
    simp only [sumStrictPairs]
    have htop : sumStrictPairs (fun i j : Fin P.numComp =>
          blowUpLogPairInt P hit i.castSucc j.castSucc) =
        sumStrictPairs (fun i j : Fin P.numComp =>
          P.pairInt i j - (if hit i && hit j then (1 : Int) else 0)) := by
      apply sumStrictPairs_congr
      intro i j hij
      have hne : i.castSucc ≠ j.castSucc :=
        fun h => Nat.ne_of_lt hij (congrArg (fun x : Fin (P.numComp + 1) => x.val) h)
      unfold blowUpLogPairInt
      simp only [hne, ite_false, Fin.lastCases_castSucc]
      cases hit i && hit j <;> simp
    have hlast : sumFin (fun i : Fin P.numComp =>
          blowUpLogPairInt P hit i.castSucc (Fin.last P.numComp)) = k := by
      have hcongr : sumFin (fun i : Fin P.numComp =>
            blowUpLogPairInt P hit i.castSucc (Fin.last P.numComp)) =
          sumFin (fun i : Fin P.numComp => if hit i then (1 : Int) else 0) := by
        apply sumFin_congr; intro i
        have hne : i.castSucc ≠ Fin.last P.numComp :=
          fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)
        unfold blowUpLogPairInt
        simp only [hne, ite_false, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [hcongr, sumFin_hit_one]
    rw [htop, hlast, sumStrictPairs_sub]
    have h2 : 2 * sumStrictPairs (fun i j => if hit i && hit j then (1 : Int) else 0) =
        k * (k - 1) := two_mul_sumStrictPairs_hit hit
    omega
  have hk_mul : k * (k - 1) = k * k - k := by rw [Int.mul_sub, Int.mul_one]
  have hc1 : logC1Sq (blowUpLog P hit hpair) = logC1Sq P - (k - 2) ^ 2 := by
    unfold logC1Sq dSq
    have hkSq : (blowUpLog P hit hpair).kSq = P.kSq - 1 := rfl
    rw [hkSq, hkDot, hself, hpair_sum, hk_mul]
    have hsq : (k - 2) ^ 2 = k * k - 4 * k + 4 := by
      rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    rw [hsq]
    omega
  have hc2 : 2 * logC2 (blowUpLog P hit hpair) = 2 * logC2 P - (k - 1) * (k - 2) := by
    unfold logC2
    have hcc2 : (blowUpLog P hit hpair).c2 = P.c2 + 1 := rfl
    have heuler : sumFin (compEuler2gMinus2 (blowUpLog P hit hpair)) =
        sumFin (compEuler2gMinus2 P) - 2 := by
      have h1 : sumFin (compEuler2gMinus2 (blowUpLog P hit hpair)) =
          kDotD (blowUpLog P hit hpair) + sumFin (blowUpLog P hit hpair).selfInt :=
        sumFin_add _ _
      have h2 : sumFin (compEuler2gMinus2 P) = kDotD P + sumFin P.selfInt :=
        sumFin_add _ _
      rw [h1, h2, hkDot, hself]; omega
    rw [hcc2, heuler]
    have hprod : (k - 1) * (k - 2) = k * k - 3 * k + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    rw [hprod]
    omega
  refine ⟨hc1, hc2, ?_⟩
  intro hle
  have hdef : 2 * logBMYDeficit (blowUpLog P hit hpair) =
      2 * logBMYDeficit P + (2 - k) * (k + 1) := by
    unfold logBMYDeficit
    have h1 : 2 * (3 * logC2 (blowUpLog P hit hpair) - logC1Sq (blowUpLog P hit hpair)) =
        3 * (2 * logC2 (blowUpLog P hit hpair)) - 2 * logC1Sq (blowUpLog P hit hpair) := by omega
    rw [h1, hc2, hc1]
    have h2 : 2 * (3 * logC2 P - logC1Sq P) = 3 * (2 * logC2 P) - 2 * logC1Sq P := by omega
    rw [h2]
    have hident : 2 * (k - 2) ^ 2 - 3 * ((k - 1) * (k - 2)) = (2 - k) * (k + 1) := by
      rw [Int.pow_succ, Int.pow_one]
      have ha : (k - 2) * (k - 2) = k * k - 4 * k + 4 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have hb : (k - 1) * (k - 2) = k * k - 3 * k + 2 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have hc : (2 - k) * (k + 1) = -(k * k) + k + 2 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one]; omega
      rw [ha, hb, hc]; omega
    omega
  have hcases : countHit hit = 0 ∨ countHit hit = 1 ∨ countHit hit = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hk0 : k = 0 := by change (countHit hit : Int) = 0; rw [h0]; rfl
    rw [hk0] at hdef
    change 2 * logBMYDeficit (blowUpLog P hit hpair) = 2 * logBMYDeficit P + 2 at hdef
    constructor <;> omega
  · have hk1 : k = 1 := by change (countHit hit : Int) = 1; rw [h1]; rfl
    rw [hk1] at hdef
    change 2 * logBMYDeficit (blowUpLog P hit hpair) = 2 * logBMYDeficit P + 2 at hdef
    constructor <;> omega
  · have hk2 : k = 2 := by change (countHit hit : Int) = 2; rw [h2]; rfl
    rw [hk2] at hdef
    change 2 * logBMYDeficit (blowUpLog P hit hpair) = 2 * logBMYDeficit P + 0 at hdef
    constructor <;> omega

-- ============================================================================
-- Part 3: d lines in general position on ℙ^2
-- ============================================================================

private lemma part3 (d : Nat) :
    logC1Sq (p2Lines d) = ((d : Int) - 3) ^ 2 ∧
    2 * logC2 (p2Lines d) = ((d : Int) - 2) * ((d : Int) - 3) ∧
    2 * logBMYDeficit (p2Lines d) = (d : Int) * ((d : Int) - 3) ∧
    (3 ≤ d → 0 ≤ logBMYDeficit (p2Lines d) ∧ (logBMYDeficit (p2Lines d) = 0 ↔ d = 3)) := by
  let n : Int := (d : Int)
  have hkDot : kDotD (p2Lines d) = -3 * n := by
    change sumFin (fun _ : Fin d => (-3 : Int)) = -3 * n; rw [sumFin_const]; omega
  have hself : sumFin (p2Lines d).selfInt = n := by
    change sumFin (fun _ : Fin d => (1 : Int)) = n; rw [sumFin_const]; omega
  have hpair : 2 * sumStrictPairs (p2Lines d).pairInt = n * (n - 1) :=
    two_mul_sumStrictPairs_const_one d
  have hc1 : logC1Sq (p2Lines d) = (n - 3) ^ 2 := by
    unfold logC1Sq dSq
    have hkSq : (p2Lines d).kSq = 9 := rfl
    rw [hkSq, hkDot, hself, hpair]
    rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one]
    omega
  have hc2 : 2 * logC2 (p2Lines d) = (n - 2) * (n - 3) := by
    unfold logC2
    have hcc2 : (p2Lines d).c2 = 3 := rfl
    have heuler : sumFin (compEuler2gMinus2 (p2Lines d)) = -2 * n := by
      have h1 : sumFin (compEuler2gMinus2 (p2Lines d)) =
          kDotD (p2Lines d) + sumFin (p2Lines d).selfInt := sumFin_add _ _
      rw [h1, hkDot, hself]; omega
    rw [hcc2, heuler]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hp : n * (n - 1) = n * n - n := by rw [Int.mul_sub, Int.mul_one]
    rw [hp] at hpair
    omega
  have hdef : 2 * logBMYDeficit (p2Lines d) = n * (n - 3) := by
    unfold logBMYDeficit
    have h1 : 2 * (3 * logC2 (p2Lines d) - logC1Sq (p2Lines d)) =
        3 * (2 * logC2 (p2Lines d)) - 2 * logC1Sq (p2Lines d) := by omega
    rw [h1, hc2, hc1]
    rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.mul_sub, Int.mul_sub, Int.mul_sub]
    omega
  refine ⟨hc1, hc2, hdef, ?_⟩
  intro hd
  have hn3 : 0 ≤ n - 3 := by omega
  have hprod_nn : 0 ≤ n * (n - 3) := Int.mul_nonneg (by omega) hn3
  refine ⟨by omega, ?_⟩
  constructor
  · intro h0
    have hprod0 : n * (n - 3) = 0 := by omega
    rcases Int.mul_eq_zero.mp hprod0 with hn0 | hn30 <;> omega
  · intro hd3
    have hn30 : n = 3 := by omega
    rw [hn30] at hdef
    omega

-- ============================================================================
-- Part 4 & 5: Hirzebruch-Holzapfel tower and Hirzebruch A_3
-- ============================================================================

private lemma part4 :
    isEllipticCuspCompactification hirzebruchHolzapfel ∧
    logC1Sq hirzebruchHolzapfel = 3 ∧
    logC2 hirzebruchHolzapfel = 1 ∧
    logBMYDeficit hirzebruchHolzapfel = 0 ∧
    ∀ m : Nat, 1 ≤ m →
      isEllipticCuspCompactification (hirzebruchHolzapfelCover m) ∧
      logC1Sq (hirzebruchHolzapfelCover m) = 3 * (m : Int) ∧
      logC2 (hirzebruchHolzapfelCover m) = (m : Int) ∧
      0 < logC1Sq (hirzebruchHolzapfelCover m) ∧
      logBMYDeficit (hirzebruchHolzapfelCover m) = 0 := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, ?_⟩
  intro m hm
  have hell : isEllipticCuspCompactification (hirzebruchHolzapfelCover m) :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  rcases part1 (hirzebruchHolzapfelCover m) hell with ⟨hc2, hc1, hdef⟩
  have hself : sumFin (hirzebruchHolzapfelCover m).selfInt = -4 * (m : Int) := by
    change sumFin (fun _ : Fin (4 * m) => (-1 : Int)) = -4 * (m : Int)
    rw [sumFin_const]
    omega
  have hc1' : logC1Sq (hirzebruchHolzapfelCover m) = 3 * (m : Int) := by
    rw [hc1, hself]; change -(m : Int) - -4 * (m : Int) = 3 * (m : Int); omega
  have hc2' : logC2 (hirzebruchHolzapfelCover m) = (m : Int) := hc2
  refine ⟨hell, hc1', hc2', by omega, ?_⟩
  rw [hdef, hself]
  change 3 * (m : Int) = -(m : Int) - -4 * (m : Int)
  omega

private lemma part5 :
    logC1Sq hirzebruchA3 = 5 ∧
    logC2 hirzebruchA3 = 2 ∧
    logBMYDeficit hirzebruchA3 = 1 :=
  ⟨by decide, by decide, by decide⟩

lemma main_proof : type_of% @OMA.S_mo_464184.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA_mo_464184

theorem OMA.solution : type_of% @OMA.S_mo_464184.main :=
  OMA_mo_464184.main_proof
