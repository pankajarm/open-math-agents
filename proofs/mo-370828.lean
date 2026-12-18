import OMAStatements.S_mo_370828

open OMA.S_mo_370828

-- ============================================================================
-- Section 1: finSum & Matrix Algebra Helpers
-- ============================================================================

private lemma finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private lemma finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, Int.add_zero]

private lemma finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private lemma finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private lemma finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

private lemma finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.mul_add]

private lemma finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.add_mul]

private lemma finSum_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact finSum_zero.symm
  | succ k ih =>
    simp only [finSum, ih, ← finSum_add]

private lemma finSum_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [finSum]
    by_cases ha : a = ⟨k, Nat.lt_succ_self k⟩
    · subst ha
      have h0 : finSum (fun i : Fin k => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero
        · intro i
          have hne : i.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
      rw [h0, if_pos rfl, Int.zero_add]
    · have hlt : a.val < k := by
        have := a.isLt
        have hne : a.val ≠ k := fun h => ha (Fin.ext h)
        omega
      let a' : Fin k := ⟨a.val, hlt⟩
      have ha' : a'.castSucc = a := Fin.ext rfl
      rw [if_neg (Ne.symm ha), Int.add_zero]
      have hcongr : finSum (fun i : Fin k => if i.castSucc = a then f i.castSucc else 0) =
          finSum (fun i : Fin k => if i = a' then f i.castSucc else 0) := by
        refine finSum_congr fun i => ?_
        by_cases hi : i = a'
        · subst hi; simp [ha']
        · have hne : i.castSucc ≠ a := fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this))
          simp [hi, hne]
      rw [hcongr, ih a' (fun i => f i.castSucc), ha']

private lemma finSum_ite_eq' {n : Nat} (a : Fin n) (f : Fin n → Int) :
    finSum (fun i => if a = i then f i else 0) = f a := by
  have : finSum (fun i => if a = i then f i else 0) = finSum (fun i => if i = a then f i else 0) :=
    finSum_congr fun i => by
      by_cases h : i = a
      · subst h; simp
      · simp [h, Ne.symm h]
  rw [this, finSum_ite_eq]

private lemma matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  calc finSum (fun k => finSum (fun l => A i l * B l k) * C k j)
      = finSum (fun k => finSum (fun l => A i l * B l k * C k j)) :=
          finSum_congr fun k => (finSum_mul_right _ _).symm
    _ = finSum (fun l => finSum (fun k => A i l * B l k * C k j)) := finSum_swap _
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * C k j))) :=
          finSum_congr fun l => finSum_congr fun k => Int.mul_assoc _ _ _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * C k j)) :=
          finSum_congr fun l => finSum_mul_left _ _

private lemma matMul_id_left {n : Nat} (A : Mat n) : matMul (matId n) A = A := by
  funext i j
  unfold matMul matId
  have h : finSum (fun k => (if i = k then (1 : Int) else 0) * A k j) =
      finSum (fun k => if i = k then A k j else 0) :=
    finSum_congr fun k => by by_cases h : i = k <;> simp [h]
  rw [h, finSum_ite_eq']

private lemma matMul_id_right {n : Nat} (A : Mat n) : matMul A (matId n) = A := by
  funext i j
  unfold matMul matId
  have h : finSum (fun k => A i k * (if k = j then (1 : Int) else 0)) =
      finSum (fun k => if k = j then A i k else 0) :=
    finSum_congr fun k => by by_cases h : k = j <;> simp [h]
  rw [h, finSum_ite_eq]

private lemma matTrans_id (n : Nat) : matTrans (matId n) = matId n := by
  funext i j; unfold matTrans matId; by_cases h : i = j <;> simp [h, eq_comm]

private lemma matTrans_mul {n : Nat} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j; unfold matTrans matMul
  exact finSum_congr fun k => Int.mul_comm _ _

private lemma matNeg_mul_left {n : Nat} (A B : Mat n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j; unfold matMul matNeg
  rw [← finSum_neg]
  exact finSum_congr fun k => Int.neg_mul _ _

private lemma matNeg_mul_right {n : Nat} (A B : Mat n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j; unfold matMul matNeg
  rw [← finSum_neg]
  exact finSum_congr fun k => Int.mul_neg _ _

private lemma matPow_conj {n : Nat} (D Dinv Φ : Mat n)
    (h1 : matMul D Dinv = matId n) (h2 : matMul Dinv D = matId n) (k : Nat) :
    matPow (matMul Dinv (matMul Φ D)) k = matMul Dinv (matMul (matPow Φ k) D) := by
  induction k with
  | zero => simp only [matPow, matMul_id_left, h2]
  | succ m ih =>
    simp only [matPow, ih]
    rw [matMul_assoc Dinv, matMul_assoc (matPow Φ m), ← matMul_assoc D Dinv, h1, matMul_id_left,
        ← matMul_assoc (matPow Φ m)]

-- ============================================================================
-- Section 2: Part 1 — Unimodular Euler Congruence Invariance
-- ============================================================================

private lemma part1_euler :
    (∀ {n : Nat} (E : Mat n), IsEulerCongruent E E) ∧
    (∀ {n : Nat} {E1 E2 : Mat n}, IsEulerCongruent E1 E2 → IsEulerCongruent E2 E1) ∧
    (∀ {n : Nat} {E1 E2 E3 : Mat n},
      IsEulerCongruent E1 E2 → IsEulerCongruent E2 E3 → IsEulerCongruent E1 E3) ∧
    (∀ {n : Nat} {E1 E2 : Mat n}, IsEulerCongruent E1 E2 → IsPosDef E1 → IsPosDef E2) ∧
    (∀ {n : Nat} {E1 E1inv E2 E2inv : Mat n},
      IsEulerCongruent E1 E2 →
      matMul E1 E1inv = matId n → matMul E1inv E1 = matId n →
      matMul E2 E2inv = matId n → matMul E2inv E2 = matId n →
      ∀ k : Nat,
        matPow (matNeg (matMul E1inv (matTrans E1))) k = matId n ↔
        matPow (matNeg (matMul E2inv (matTrans E2))) k = matId n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n E
    exact ⟨matId n, matId n, matMul_id_left _, matMul_id_left _,
      by rw [matTrans_id, matMul_id_left, matMul_id_right]⟩
  · intro n E1 E2 ⟨D, Dinv, h1, h2, hE⟩
    refine ⟨Dinv, D, h2, h1, ?_⟩
    have ht : matMul (matTrans Dinv) (matTrans D) = matId n := by
      rw [← matTrans_mul, h1, matTrans_id]
    rw [← hE, ← matMul_assoc, ← matMul_assoc, ht, matMul_id_left, matMul_assoc, h1, matMul_id_right]
  · intro n E1 E2 E3 ⟨D1, D1i, h11, h12, hE1⟩ ⟨D2, D2i, h21, h22, hE2⟩
    refine ⟨matMul D1 D2, matMul D2i D1i, ?_, ?_, ?_⟩
    · rw [matMul_assoc, ← matMul_assoc D2 D2i, h21, matMul_id_left, h11]
    · rw [matMul_assoc, ← matMul_assoc D1i D1, h12, matMul_id_left, h22]
    · rw [matTrans_mul, ← matMul_assoc E1, matMul_assoc (matTrans D2),
          ← matMul_assoc (matTrans D1) (matMul E1 D1), hE1, hE2]
  · intro n E1 E2 ⟨D, Dinv, h1, h2, hE⟩ hpd x hx
    let y : Fin n → Int := fun a => finSum (fun i => D a i * x i)
    have htits : titsForm E2 x = titsForm E1 y := by
      rw [← hE]
      unfold titsForm matMul matTrans
      -- Expand LHS: ∑_i ∑_j x_i * (∑_a D_{a,i} * (∑_b E1_{a,b} * D_{b,j})) * x_j
      have h1' : finSum (fun i => finSum (fun j =>
          x i * finSum (fun a => D a i * finSum (fun b => E1 a b * D b j)) * x j)) =
          finSum (fun a => finSum (fun b =>
            finSum (fun i => D a i * x i) * E1 a b * finSum (fun j => D b j * x j))) := by
        calc finSum (fun i => finSum (fun j =>
              x i * finSum (fun a => D a i * finSum (fun b => E1 a b * D b j)) * x j))
            = finSum (fun i => finSum (fun j =>
                finSum (fun a => finSum (fun b => (D a i * x i) * E1 a b * (D b j * x j))))) := by
                refine finSum_congr fun i => finSum_congr fun j => ?_
                rw [← finSum_mul_left, ← finSum_mul_right]
                refine finSum_congr fun a => ?_
                rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_right]
                refine finSum_congr fun b => by grind
          _ = finSum (fun a => finSum (fun i =>
                finSum (fun j => finSum (fun b => (D a i * x i) * E1 a b * (D b j * x j))))) := by
                have hsw1 : finSum (fun i => finSum (fun j => finSum (fun a => finSum (fun b => (D a i * x i) * E1 a b * (D b j * x j))))) =
                    finSum (fun i => finSum (fun a => finSum (fun j => finSum (fun b => (D a i * x i) * E1 a b * (D b j * x j))))) :=
                  finSum_congr fun i => finSum_swap _
                rw [hsw1, finSum_swap]
          _ = finSum (fun a => finSum (fun b =>
                finSum (fun i => finSum (fun j => (D a i * x i) * E1 a b * (D b j * x j))))) := by
                refine finSum_congr fun a => ?_
                have hsw : finSum (fun i => finSum (fun j => finSum (fun b => (D a i * x i) * E1 a b * (D b j * x j)))) =
                    finSum (fun i => finSum (fun b => finSum (fun j => (D a i * x i) * E1 a b * (D b j * x j)))) :=
                  finSum_congr fun i => finSum_swap _
                rw [hsw, finSum_swap]
          _ = finSum (fun a => finSum (fun b =>
                finSum (fun i => D a i * x i) * E1 a b * finSum (fun j => D b j * x j))) := by
                refine finSum_congr fun a => finSum_congr fun b => ?_
                rw [← finSum_mul_right, ← finSum_mul_right]
                refine finSum_congr fun i => ?_
                rw [← finSum_mul_left]
      exact h1'
    rw [htits]
    apply hpd y
    obtain ⟨i0, hi0⟩ := hx
    apply Classical.byContradiction
    intro hy0
    have hy_all : ∀ a, y a = 0 := fun a => Classical.byContradiction fun h => hy0 ⟨a, h⟩
    have hxi0 : x i0 = 0 := by
      have hrec : finSum (fun a => Dinv i0 a * y a) = x i0 := by
        calc finSum (fun a => Dinv i0 a * finSum (fun j => D a j * x j))
            = finSum (fun a => finSum (fun j => Dinv i0 a * D a j * x j)) := by
                refine finSum_congr fun a => ?_
                rw [← finSum_mul_left]
                refine finSum_congr fun j => (Int.mul_assoc _ _ _).symm
          _ = finSum (fun j => finSum (fun a => Dinv i0 a * D a j) * x j) := by
                rw [finSum_swap]
                refine finSum_congr fun j => finSum_mul_right _ _
          _ = finSum (fun j => (if i0 = j then (1 : Int) else 0) * x j) := by
                refine finSum_congr fun j => ?_
                have := congrFun (congrFun h2 i0) j
                simpa [matMul, matId] using congrArg (· * x j) this
          _ = x i0 := by
                have : finSum (fun j => (if i0 = j then (1 : Int) else 0) * x j) =
                    finSum (fun j => if i0 = j then x j else 0) :=
                  finSum_congr fun j => by by_cases h : i0 = j <;> simp [h]
                rw [this, finSum_ite_eq']
      rw [← hrec]
      rw [finSum_congr (g := fun _ => 0) (fun a => by rw [hy_all a, Int.mul_zero])]
      exact finSum_zero
    exact hi0 hxi0
  · intro n E1 E1inv E2 E2inv ⟨D, Dinv, h1, h2, hE⟩ hE1r hE1l hE2r hE2l k
    have hDt : matMul (matTrans Dinv) (matTrans D) = matId n := by
      rw [← matTrans_mul, h1, matTrans_id]
    have hDt' : matMul (matTrans D) (matTrans Dinv) = matId n := by
      rw [← matTrans_mul, h2, matTrans_id]
    have hE2inv_eq : E2inv = matMul Dinv (matMul E1inv (matTrans Dinv)) := by
      have hmul : matMul E2 (matMul Dinv (matMul E1inv (matTrans Dinv))) = matId n := by
        rw [← hE, matMul_assoc (matTrans D), matMul_assoc E1, ← matMul_assoc D Dinv, h1,
            matMul_id_left, ← matMul_assoc E1 E1inv, hE1r, matMul_id_left, hDt']
      calc E2inv = matMul E2inv (matId n) := (matMul_id_right _).symm
        _ = matMul E2inv (matMul E2 (matMul Dinv (matMul E1inv (matTrans Dinv)))) := by rw [hmul]
        _ = matMul (matMul E2inv E2) (matMul Dinv (matMul E1inv (matTrans Dinv))) := (matMul_assoc _ _ _).symm
        _ = matMul Dinv (matMul E1inv (matTrans Dinv)) := by rw [hE2l, matMul_id_left]
    have hΦ2 : matNeg (matMul E2inv (matTrans E2)) =
        matMul Dinv (matMul (matNeg (matMul E1inv (matTrans E1))) D) := by
      rw [hE2inv_eq, ← hE, matTrans_mul, matTrans_mul]
      have htrans_trans : matTrans (matTrans D) = D := rfl
      rw [htrans_trans, matNeg_mul_left, matNeg_mul_right]
      congr 1
      rw [matMul_assoc Dinv, matMul_assoc E1inv, matMul_assoc (matTrans D) (matTrans E1) D,
          ← matMul_assoc (matTrans Dinv) (matTrans D), hDt, matMul_id_left, ← matMul_assoc E1inv]
    rw [hΦ2, matPow_conj D Dinv _ h1 h2 k]
    constructor
    · intro hp; rw [hp, matMul_id_left, h2]
    · intro hp
      calc matPow (matNeg (matMul E1inv (matTrans E1))) k
          = matMul (matId n) (matMul (matPow (matNeg (matMul E1inv (matTrans E1))) k) (matId n)) := by
              rw [matMul_id_right, matMul_id_left]
        _ = matMul D (matMul (matMul Dinv (matMul (matPow (matNeg (matMul E1inv (matTrans E1))) k) D)) Dinv) := by
              rw [← h1, matMul_assoc D, matMul_assoc Dinv, matMul_assoc _ D Dinv]
        _ = matId n := by rw [hp, matMul_id_left, h1]

-- ============================================================================
-- Section 3: Part 2 — BGP Sink Reflection Theorem
-- ============================================================================

private lemma part2_bgp {n : Nat} (Q : Quiver n) (v : Fin n) (hsink : IsSink Q v) :
    (∀ x : Fin n → Int, bgpReflectionMap Q v (bgpReflectionMap Q v x) = x) ∧
    (∀ x y : Fin n → Int,
      ringelForm (bgpReflect Q v) (bgpReflectionMap Q v x) (bgpReflectionMap Q v y) =
        ringelForm Q x y) := by
  have hsum_same : ∀ x : Fin n → Int,
      finSum (fun k => Int.ofNat (Q.arrows k v) * bgpReflectionMap Q v x k) =
      finSum (fun k => Int.ofNat (Q.arrows k v) * x k) := by
    intro x
    refine finSum_congr fun k => ?_
    by_cases hk : k = v
    · subst hk; simp [Q.no_loops]
    · simp [bgpReflectionMap, hk]
  constructor
  · intro x
    funext i
    by_cases hi : i = v
    · subst hi
      rw [bgpReflectionMap, if_pos rfl, hsum_same x]
      simp only [bgpReflectionMap, ↓reduceIte]
      omega
    · simp only [bgpReflectionMap, hi, ↓reduceIte]
  · intro x y
    let Sx : Int := finSum (fun k => Int.ofNat (Q.arrows k v) * x k)
    let Sy : Int := finSum (fun k => Int.ofNat (Q.arrows k v) * y k)
    let x' := bgpReflectionMap Q v x
    let y' := bgpReflectionMap Q v y
    -- Expand ringelForm Q x y = ∑_i x_i y_i - ∑_i ∑_j a_{i,j} x_i y_j
    have hexpand : ∀ (Q' : Quiver n) (u w : Fin n → Int),
        ringelForm Q' u w =
          finSum (fun i => u i * w i) -
          finSum (fun i => finSum (fun j => Int.ofNat (Q'.arrows i j) * u i * w j)) := by
      intro Q' u w
      unfold ringelForm ringelMat
      have h1 : ∀ i : Fin n,
          finSum (fun j => u i * ((if i = j then (1 : Int) else 0) - Int.ofNat (Q'.arrows i j)) * w j) =
          u i * w i - finSum (fun j => Int.ofNat (Q'.arrows i j) * u i * w j) := by
        intro i
        have hsub : finSum (fun j => u i * ((if i = j then (1 : Int) else 0) - Int.ofNat (Q'.arrows i j)) * w j) =
            finSum (fun j => (if i = j then u i * w j else 0) - Int.ofNat (Q'.arrows i j) * u i * w j) := by
          refine finSum_congr fun j => ?_
          by_cases hij : i = j <;> simp [hij] <;> grind
        rw [hsub, finSum_sub, finSum_ite_eq']
      rw [finSum_congr h1, finSum_sub]
    rw [hexpand (bgpReflect Q v) x' y', hexpand Q x y]
    -- Split ∑_i u_i w_i into (i = v) + (i ≠ v)
    have hdiag : finSum (fun i => x' i * y' i) - finSum (fun i => x i * y i) =
        (Sx - x v) * (Sy - y v) - x v * y v := by
      rw [← finSum_sub]
      have hcongr : finSum (fun i => x' i * y' i - x i * y i) =
          finSum (fun i => if i = v then (Sx - x v) * (Sy - y v) - x v * y v else 0) := by
        refine finSum_congr fun i => ?_
        by_cases hi : i = v
        · subst hi; simp [x', y', bgpReflectionMap, Sx, Sy]
        · simp [x', y', bgpReflectionMap, hi]
      rw [hcongr, finSum_ite_eq]
    -- Compare the arrow sums!
    have harrows :
        finSum (fun i => finSum (fun j => Int.ofNat ((bgpReflect Q v).arrows i j) * x' i * y' j)) -
        finSum (fun i => finSum (fun j => Int.ofNat (Q.arrows i j) * x i * y j)) =
        (Sx - x v) * Sy - Sx * y v := by
      rw [← finSum_sub]
      -- Inner term for i = v: (bgpReflect Q v).arrows v j = Q.arrows j v, Q.arrows v j = 0 (sink!)
      -- Inner term for i ≠ v: (bgpReflect Q v).arrows i j = if j = v then 0 else Q.arrows i j
      have hterm : ∀ i : Fin n,
          finSum (fun j => Int.ofNat ((bgpReflect Q v).arrows i j) * x' i * y' j) -
          finSum (fun j => Int.ofNat (Q.arrows i j) * x i * y j) =
          (if i = v then (Sx - x v) * Sy else 0) - Int.ofNat (Q.arrows i v) * x i * y v := by
        intro i
        by_cases hi : i = v
        · subst hi
          have hq0 : finSum (fun j => Int.ofNat (Q.arrows i j) * x i * y j) = 0 := by
            rw [finSum_congr (g := fun _ => 0) (fun j => by simp [hsink j])]
            exact finSum_zero
          rw [hq0, Int.sub_zero, if_pos rfl, Q.no_loops]
          have h1 : finSum (fun j => Int.ofNat ((bgpReflect Q i).arrows i j) * x' i * y' j) =
              (Sx - x i) * finSum (fun j => Int.ofNat (Q.arrows j i) * y' j) := by
            rw [← finSum_mul_left]
            refine finSum_congr fun j => ?_
            simp only [bgpReflect, x', bgpReflectionMap, ↓reduceIte, Sx]
            grind
          rw [h1, hsum_same y]
          change (Sx - x i) * Sy = (Sx - x i) * Sy - Int.ofNat 0 * x i * y i
          simp
        · rw [if_neg hi, Int.zero_sub, ← finSum_sub]
          have hcongr : finSum (fun j => Int.ofNat ((bgpReflect Q v).arrows i j) * x' i * y' j -
              Int.ofNat (Q.arrows i j) * x i * y j) =
              finSum (fun j => if j = v then -(Int.ofNat (Q.arrows i v) * x i * y v) else 0) := by
            refine finSum_congr fun j => ?_
            by_cases hj : j = v
            · subst hj; simp [bgpReflect, hi]
            · simp [bgpReflect, x', y', bgpReflectionMap, hi, hj]
          rw [hcongr, finSum_ite_eq]
      rw [finSum_congr hterm, finSum_sub, finSum_ite_eq]
      congr 1
      rw [finSum_mul_right]
    grind

-- ============================================================================
-- Section 4: Part 3 — Complete Classification of kA_3 Derived Equivalence Class
-- ============================================================================

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma permEquiv_sum {A B : Mat 3} (h : IsPermEquiv A B) :
    finSum (fun i => finSum (fun j => A i j)) = finSum (fun i => finSum (fun j => B i j)) := by
  rcases h with ⟨σ, τ, hτσ, hστ, hAB⟩
  -- σ is a bijection on Fin 3, so {σ 0, σ 1, σ 2} = {0, 1, 2}
  have hbij : ∀ f : Fin 3 → Int, finSum (fun i => f (σ i)) = finSum f := by
    intro f
    have h01 : σ 0 ≠ σ 1 := fun h => by have := congrArg τ h; rw [hτσ, hτσ] at this; exact absurd this (by decide)
    have h02 : σ 0 ≠ σ 2 := fun h => by have := congrArg τ h; rw [hτσ, hτσ] at this; exact absurd this (by decide)
    have h12 : σ 1 ≠ σ 2 := fun h => by have := congrArg τ h; rw [hτσ, hτσ] at this; exact absurd this (by decide)
    simp only [finSum]
    rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;>
    simp_all <;> omega
  calc finSum (fun i => finSum (fun j => A i j))
      = finSum (fun i => finSum (fun j => A (σ i) j)) := (hbij _).symm
    _ = finSum (fun i => finSum (fun j => A (σ i) (σ j))) := finSum_congr fun i => (hbij _).symm
    _ = finSum (fun i => finSum (fun j => B i j)) := finSum_congr fun i => finSum_congr fun j => hAB i j

private lemma permEquiv_has_row3 {A B : Mat 3} (h : IsPermEquiv A B) :
    (∃ i : Fin 3, ∀ j : Fin 3, A i j = 1) ↔ (∃ i : Fin 3, ∀ j : Fin 3, B i j = 1) := by
  rcases h with ⟨σ, τ, hτσ, hστ, hAB⟩
  constructor
  · rintro ⟨i, hi⟩; exact ⟨τ i, fun j => by rw [← hAB, hστ]; exact hi (σ j)⟩
  · rintro ⟨i, hi⟩; exact ⟨σ i, fun j => by have := hi (τ j); rw [← hAB, hστ] at this; exact this⟩

private lemma permEquiv_has_col3 {A B : Mat 3} (h : IsPermEquiv A B) :
    (∃ j : Fin 3, ∀ i : Fin 3, A i j = 1) ↔ (∃ j : Fin 3, ∀ i : Fin 3, B i j = 1) := by
  rcases h with ⟨σ, τ, hτσ, hστ, hAB⟩
  constructor
  · rintro ⟨j, hj⟩; exact ⟨τ j, fun i => by rw [← hAB, hστ]; exact hj (σ i)⟩
  · rintro ⟨j, hj⟩; exact ⟨σ j, fun i => by have := hj (τ i); rw [← hAB, hστ] at this; exact this⟩

private lemma part3_noniso :
    ¬ IsPermEquiv (cartanTree3 a3Linear) (cartanTree3 a3Sink) ∧
    ¬ IsPermEquiv (cartanTree3 a3Linear) (cartanTree3 a3Source) ∧
    ¬ IsPermEquiv (cartanTree3 a3Linear) (cartanTree3 a3RadSqZero) ∧
    ¬ IsPermEquiv (cartanTree3 a3Sink) (cartanTree3 a3Source) ∧
    ¬ IsPermEquiv (cartanTree3 a3Sink) (cartanTree3 a3RadSqZero) ∧
    ¬ IsPermEquiv (cartanTree3 a3Source) (cartanTree3 a3RadSqZero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := permEquiv_sum h; revert this; decide
  · intro h; have := permEquiv_sum h; revert this; decide
  · intro h; have := permEquiv_sum h; revert this; decide
  · intro h; have := (permEquiv_has_col3 h).mp (by decide); revert this; decide
  · intro h; have := (permEquiv_has_col3 h).mp (by decide); revert this; decide
  · intro h; have := (permEquiv_has_row3 h).mp (by decide); revert this; decide

-- Helper to build IsPermEquiv from a triple of distinct Fin 3 elements (a, b, c)
private lemma mkPermEquiv3 {A B : Mat 3} (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h00 : A a a = B 0 0) (h01 : A a b = B 0 1) (h02 : A a c = B 0 2)
    (h10 : A b a = B 1 0) (h11 : A b b = B 1 1) (h12 : A b c = B 1 2)
    (h20 : A c a = B 2 0) (h21 : A c b = B 2 1) (h22 : A c c = B 2 2) :
    IsPermEquiv A B := by
  let σ : Fin 3 → Fin 3 := fun i => if i = 0 then a else if i = 1 then b else c
  let τ : Fin 3 → Fin 3 := fun x => if x = a then 0 else if x = b then 1 else 2
  refine ⟨σ, τ, ?_, ?_, ?_⟩
  · intro i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [σ, τ, hab.symm, hac.symm, hbc.symm]
  · intro x
    rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;>
    rcases fin3_cases x with rfl | rfl | rfl <;>
    simp_all [σ, τ]
  · intro i j
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    simp [σ, h00, h01, h02, h10, h11, h12, h20, h21, h22]

private lemma part3_classify (B : TreeBoundQuiver3) :
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Linear) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Sink) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3Source) ∨
    IsPermEquiv (cartanTree3 B) (cartanTree3 a3RadSqZero) := by
  have h00 := B.no_loops 0; have h11 := B.no_loops 1; have h22 := B.no_loops 2
  have h01 := B.simple_asym 0 1; have h02 := B.simple_asym 0 2; have h12 := B.simple_asym 1 2
  have hsum : B.adj 0 1 + B.adj 0 2 + B.adj 1 0 + B.adj 1 2 + B.adj 2 0 + B.adj 2 1 = 2 := by
    have h := B.two_edges
    change 0 + (0 + B.adj 0 0 + B.adj 0 1 + B.adj 0 2) +
           (0 + B.adj 1 0 + B.adj 1 1 + B.adj 1 2) +
           (0 + B.adj 2 0 + B.adj 2 1 + B.adj 2 2) = 2 at h
    omega
  -- The 6 off-diagonal entries e01, e10, e02, e20, e12, e21 are in {0, 1} and sum to 2,
  -- with e01+e10 ≤ 1, e02+e20 ≤ 1, e12+e21 ≤ 1.
  -- So there are 3 pairs of vertices, and exactly 2 pairs have an edge!
  -- Each of the 4 cases is determined by the 2 edges (a, b, c) with middle vertex m!
  have hcase : ∀ a m c : Fin 3, a ≠ m → m ≠ c → a ≠ c →
      B.adj a c = 0 → B.adj c a = 0 →
      (B.adj a m = 1 ∧ B.adj m c = 1 ∧ B.adj m a = 0 ∧ B.adj c m = 0) ∨
      (B.adj a m = 1 ∧ B.adj c m = 1 ∧ B.adj m a = 0 ∧ B.adj m c = 0) ∨
      (B.adj m a = 1 ∧ B.adj m c = 1 ∧ B.adj a m = 0 ∧ B.adj c m = 0) →
      IsPermEquiv (cartanTree3 B) (cartanTree3 a3Linear) ∨
      IsPermEquiv (cartanTree3 B) (cartanTree3 a3Sink) ∨
      IsPermEquiv (cartanTree3 B) (cartanTree3 a3Source) ∨
      IsPermEquiv (cartanTree3 B) (cartanTree3 a3RadSqZero) := by
    intro a m c ham hmc hac h_ac h_ca hdir
    have hdisj : ∀ x : Fin 3, x = a ∨ x = m ∨ x = c := by
      intro x
      rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases m with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;>
      rcases fin3_cases x with rfl | rfl | rfl <;> simp_all
    have hpath : ∀ u w : Fin 3,
        ((B.adj u 0 = 1 ∧ B.adj 0 w = 1 ∧ B.rel u 0 w = false) ∨
         (B.adj u 1 = 1 ∧ B.adj 1 w = 1 ∧ B.rel u 1 w = false) ∨
         (B.adj u 2 = 1 ∧ B.adj 2 w = 1 ∧ B.rel u 2 w = false)) ↔
        (B.adj u a = 1 ∧ B.adj a w = 1 ∧ B.rel u a w = false) ∨
        (B.adj u m = 1 ∧ B.adj m w = 1 ∧ B.rel u m w = false) ∨
        (B.adj u c = 1 ∧ B.adj c w = 1 ∧ B.rel u c w = false) := by
      intro u w
      rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases m with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl <;> simp_all <;> grind
    rcases hdir with ⟨ham1, hmc1, hma0, hcm0⟩ | ⟨ham1, hcm1, hma0, hmc0⟩ | ⟨hma1, hmc1, ham0, hcm0⟩
    · -- a → m → c: either rel a m c = false (a3Linear) or true (a3RadSqZero)
      cases hrel : B.rel a m c
      · left
        refine mkPermEquiv3 a m c ham hac hmc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (unfold cartanTree3 a3Linear; simp [ham, hmc, hac, ham.symm, hmc.symm, hac.symm,
          ham1, hmc1, hma0, hcm0, h_ac, h_ca, hpath, hrel, B.no_loops])
      · right; right; right
        refine mkPermEquiv3 a m c ham hac hmc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (unfold cartanTree3 a3RadSqZero; simp [ham, hmc, hac, ham.symm, hmc.symm, hac.symm,
          ham1, hmc1, hma0, hcm0, h_ac, h_ca, hpath, hrel, B.no_loops])
    · -- a → m ← c: a3Sink
      right; left
      refine mkPermEquiv3 a m c ham hac hmc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (unfold cartanTree3 a3Sink; simp [ham, hmc, hac, ham.symm, hmc.symm, hac.symm,
        ham1, hcm1, hma0, hmc0, h_ac, h_ca, hpath, B.no_loops])
    · -- a ← m → c: a3Source
      right; right; left
      refine mkPermEquiv3 a m c ham hac hmc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (unfold cartanTree3 a3Source; simp [ham, hmc, hac, ham.symm, hmc.symm, hac.symm,
        hma1, hmc1, ham0, hcm0, h_ac, h_ca, hpath, B.no_loops])
  -- Now split on which of the 3 pairs {0,1}, {0,2}, {1,2} has NO edge!
  by_cases h02_0 : B.adj 0 2 = 0 ∧ B.adj 2 0 = 0
  · -- Middle vertex is 1
    by_cases h01_1 : B.adj 0 1 = 1
    · by_cases h12_1 : B.adj 1 2 = 1
      · exact hcase 0 1 2 (by decide) (by decide) (by decide) h02_0.1 h02_0.2
          (Or.inl ⟨h01_1, h12_1, by omega, by omega⟩)
      · exact hcase 0 1 2 (by decide) (by decide) (by decide) h02_0.1 h02_0.2
          (Or.inr (Or.inl ⟨h01_1, by omega, by omega, by omega⟩))
    · by_cases h12_1 : B.adj 1 2 = 1
      · exact hcase 0 1 2 (by decide) (by decide) (by decide) h02_0.1 h02_0.2
          (Or.inr (Or.inr ⟨by omega, h12_1, by omega, by omega⟩))
      · exact hcase 2 1 0 (by decide) (by decide) (by decide) h02_0.2 h02_0.1
          (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  · by_cases h12_0 : B.adj 1 2 = 0 ∧ B.adj 2 1 = 0
    · -- Middle vertex is 0
      by_cases h10_1 : B.adj 1 0 = 1
      · by_cases h02_1 : B.adj 0 2 = 1
        · exact hcase 1 0 2 (by decide) (by decide) (by decide) h12_0.1 h12_0.2
            (Or.inl ⟨h10_1, h02_1, by omega, by omega⟩)
        · exact hcase 1 0 2 (by decide) (by decide) (by decide) h12_0.1 h12_0.2
            (Or.inr (Or.inl ⟨h10_1, by omega, by omega, by omega⟩))
      · by_cases h02_1 : B.adj 0 2 = 1
        · exact hcase 1 0 2 (by decide) (by decide) (by decide) h12_0.1 h12_0.2
            (Or.inr (Or.inr ⟨by omega, h02_1, by omega, by omega⟩))
        · exact hcase 2 0 1 (by decide) (by decide) (by decide) h12_0.2 h12_0.1
            (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    · -- Middle vertex is 2 (since 0-1 has no edge)
      have h01_0 : B.adj 0 1 = 0 ∧ B.adj 1 0 = 0 := by omega
      by_cases h02_1 : B.adj 0 2 = 1
      · by_cases h21_1 : B.adj 2 1 = 1
        · exact hcase 0 2 1 (by decide) (by decide) (by decide) h01_0.1 h01_0.2
            (Or.inl ⟨h02_1, h21_1, by omega, by omega⟩)
        · exact hcase 0 2 1 (by decide) (by decide) (by decide) h01_0.1 h01_0.2
            (Or.inr (Or.inl ⟨h02_1, by omega, by omega, by omega⟩))
      · by_cases h21_1 : B.adj 2 1 = 1
        · exact hcase 0 2 1 (by decide) (by decide) (by decide) h01_0.1 h01_0.2
            (Or.inr (Or.inr ⟨by omega, h21_1, by omega, by omega⟩))
        · exact hcase 1 2 0 (by decide) (by decide) (by decide) h01_0.2 h01_0.1
            (Or.inl ⟨by omega, by omega, by omega, by omega⟩)

private def mat3Of (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22
    | _, _ => 0

private lemma mat3_eq_of_forall {A B : Mat 3} (h : ∀ i j : Fin 3, A i j = B i j) : A = B := by
  funext i j; exact h i j

private lemma part3_congruent :
    IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3Sink) ∧
    IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3Source) ∧
    IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3RadSqZero) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨mat3Of (-1) (-1) 0 1 0 0 0 1 1, mat3Of 0 1 0 (-1) (-1) 0 1 1 1,
      mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide)⟩
  · refine ⟨mat3Of (-1) (-1) 0 0 0 (-1) 0 1 1, mat3Of (-1) (-1) (-1) 0 1 1 0 (-1) 0,
      mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide)⟩
  · refine ⟨mat3Of (-1) (-1) 0 1 0 0 0 0 (-1), mat3Of 0 1 0 (-1) (-1) 0 0 0 (-1),
      mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide)⟩

private lemma int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have := Int.mul_nonneg h' h'
    grind

private lemma int_sq_pos {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact Int.mul_pos h h
  · have h' : 0 < -a := by omega
    have := Int.mul_pos h' h'
    grind

private lemma posDef_a3Linear : IsPosDef (cartanTree3 a3Linear) := by
  intro x ⟨i, hi⟩
  have hform : titsForm (cartanTree3 a3Linear) x =
      x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 0 * x 1 + x 1 * x 2 + x 0 * x 2 := by
    unfold titsForm
    simp only [finSum, cartanTree3, a3Linear]
    grind
  have h2 : 2 * titsForm (cartanTree3 a3Linear) x =
      (x 0 + x 1 + x 2) * (x 0 + x 1 + x 2) + x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    rw [hform]; grind
  have hpos : 0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    rcases fin3_cases i with rfl | rfl | rfl
    · have := int_sq_pos hi; have := int_sq_nonneg (x 1); have := int_sq_nonneg (x 2); omega
    · have := int_sq_pos hi; have := int_sq_nonneg (x 0); have := int_sq_nonneg (x 2); omega
    · have := int_sq_pos hi; have := int_sq_nonneg (x 0); have := int_sq_nonneg (x 1); omega
  have := int_sq_nonneg (x 0 + x 1 + x 2)
  omega

private lemma part3_invariants :
    ∀ B ∈ [a3Linear, a3Sink, a3Source, a3RadSqZero],
      IsPosDef (cartanTree3 B) ∧
      ∃ Cinv : Mat 3,
        matMul (cartanTree3 B) Cinv = matId 3 ∧
        matMul Cinv (cartanTree3 B) = matId 3 ∧
        let Φ := matNeg (matMul Cinv (matTrans (cartanTree3 B)))
        matPow Φ 4 = matId 3 ∧
        matPow Φ 1 ≠ matId 3 ∧
        matPow Φ 2 ≠ matId 3 ∧
        matPow Φ 3 ≠ matId 3 := by
  intro B hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl
  · refine ⟨posDef_a3Linear, mat3Of 1 (-1) 0 0 1 (-1) 0 0 1,
      mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide),
      mat3_eq_of_forall (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide)⟩
  · refine ⟨part1_euler.2.2.2.1 part3_congruent.1 posDef_a3Linear,
      mat3Of 1 (-1) 0 0 1 0 0 (-1) 1,
      mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide),
      mat3_eq_of_forall (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide)⟩
  · refine ⟨part1_euler.2.2.2.1 part3_congruent.2.1 posDef_a3Linear,
      mat3Of 1 0 0 (-1) 1 (-1) 0 0 1,
      mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide),
      mat3_eq_of_forall (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide)⟩
  · refine ⟨part1_euler.2.2.2.1 part3_congruent.2.2 posDef_a3Linear,
      mat3Of 1 (-1) 1 0 1 (-1) 0 0 1,
      mat3_eq_of_forall (by decide), mat3_eq_of_forall (by decide),
      mat3_eq_of_forall (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide),
      fun h => absurd (congrFun (congrFun h 0) 0) (by decide)⟩

-- ============================================================================
-- Section 5: Part 4 — Dynkin vs. Affine Separation
-- ============================================================================

private lemma part4_sep :
    IsPosDef (ringelMat a2Quiver) ∧
    ¬ IsPosDef (ringelMat kroneckerQuiver) ∧
    ¬ IsEulerCongruent (ringelMat a2Quiver) (ringelMat kroneckerQuiver) := by
  have ha2 : IsPosDef (ringelMat a2Quiver) := by
    intro x ⟨i, hi⟩
    have hform : titsForm (ringelMat a2Quiver) x = x 0 * x 0 + x 1 * x 1 - x 0 * x 1 := by
      unfold titsForm ringelMat a2Quiver
      simp only [finSum]
      grind
    have h2 : 2 * titsForm (ringelMat a2Quiver) x =
        (x 0 - x 1) * (x 0 - x 1) + x 0 * x 0 + x 1 * x 1 := by
      rw [hform]; grind
    have hpos : 0 < x 0 * x 0 + x 1 * x 1 := by
      have hi2 : i = 0 ∨ i = 1 := by
        rcases i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi2 with rfl | rfl
      · have := int_sq_pos hi; have := int_sq_nonneg (x 1); omega
      · have := int_sq_pos hi; have := int_sq_nonneg (x 0); omega
    have := int_sq_nonneg (x 0 - x 1)
    omega
  have hkron : ¬ IsPosDef (ringelMat kroneckerQuiver) := by
    intro hpd
    have hpos := hpd (fun _ => 1) ⟨0, by decide⟩
    have h0 : titsForm (ringelMat kroneckerQuiver) (fun _ => 1) = 0 := by decide
    rw [h0] at hpos
    omega
  exact ⟨ha2, hkron, fun h => hkron (part1_euler.2.2.2.1 h ha2)⟩

-- ============================================================================
-- Main Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_370828.main :=
  ⟨part1_euler, part2_bgp, ⟨part3_noniso, part3_classify, part3_congruent, part3_invariants⟩, part4_sep⟩
