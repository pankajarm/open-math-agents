import OMAStatements.S_mo_450345

namespace OMA.S_mo_450345

private lemma lBar_lBar (f : Laurent) : lBar (lBar f) = f := by
  funext k
  unfold lBar
  rw [Int.neg_neg]

private lemma lBar_lAdd (f g : Laurent) : lBar (lAdd f g) = lAdd (lBar f) (lBar g) := rfl

private lemma lBar_lNeg (f : Laurent) : lBar (lNeg f) = lNeg (lBar f) := rfl

private lemma lBar_lOne : lBar lOne = lOne := by
  funext k
  unfold lBar lOne
  by_cases hk : k = 0
  · subst hk; rfl
  · have hnk : -k ≠ 0 := by omega
    rw [if_neg hnk, if_neg hk]

private lemma lBar_lShift (d : Int) (f : Laurent) :
    lBar (lShift d f) = lShift (-d) (lBar f) := by
  funext k
  unfold lBar lShift
  have h : -k - d = -(k - -d) := by omega
  rw [h]

private lemma isNegDeg_lZero : isNegDeg lZero := fun _ _ => rfl

private lemma isNegDeg_lAdd (f g : Laurent) (hf : isNegDeg f) (hg : isNegDeg g) :
    isNegDeg (lAdd f g) := by
  intro k hk
  unfold lAdd
  rw [hf k hk, hg k hk]
  rfl

private lemma isNegDeg_lNeg (f : Laurent) (hf : isNegDeg f) : isNegDeg (lNeg f) := by
  intro k hk
  unfold lNeg
  rw [hf k hk]
  rfl

private lemma isNegDeg_lShift (d : Int) (f : Laurent) (hd : d ≤ 0) (hf : isNegDeg f) :
    isNegDeg (lShift d f) := by
  intro k hk
  unfold lShift
  exact hf (k - d) (by omega)

private lemma isBarInv_isNegDeg_eq_zero (f : Laurent) (hb : isBarInv f) (hn : isNegDeg f) :
    f = lZero := by
  funext k
  by_cases hk : 0 ≤ k
  · exact hn k hk
  · have hnk : 0 ≤ -k := by omega
    have h1 : f k = lBar f k := (congrFun hb k).symm
    rw [h1]
    exact hn (-k) hnk

private lemma part2 (barM : (Nat → Laurent) → (Nat → Laurent)) (n : Nat) (x : Nat → Laurent)
    (htri : isUpperTriBar barM) (hinv : barM x = x)
    (hvan : ∀ j, n ≤ j → x j = lZero) (hneg : ∀ j, isNegDeg (x j)) :
    ∀ j, x j = lZero := by
  induction n with
  | zero =>
    intro j
    exact hvan j (Nat.zero_le j)
  | succ n ih =>
    have hgt : ∀ j, n < j → x j = lZero := fun j hj => hvan j hj
    have hdiag : barM x n = lBar (x n) := htri.2 x n hgt
    have hxn_inv : isBarInv (x n) := by
      unfold isBarInv
      rw [← hdiag, hinv]
    have hxn_zero : x n = lZero := isBarInv_isNegDeg_eq_zero (x n) hxn_inv (hneg n)
    apply ih
    intro j hj
    by_cases hjn : j = n
    · subst hjn; exact hxn_zero
    · exact hvan j (by omega)

private lemma part3 (barM : (Nat → Laurent) → (Nat → Laurent)) (i : Nat) (b1 b2 : Nat → Laurent)
    (htri : isUpperTriBar barM) (hb1 : isCanonicalAt barM i b1) (hb2 : isCanonicalAt barM i b2) :
    ∀ j, b1 j = b2 j := by
  let x : Nat → Laurent := vSub b1 b2
  have hinv : barM x = x := by
    change barM (vSub b1 b2) = vSub b1 b2
    rw [htri.1, hb1.1, hb2.1]
  have hvan : ∀ j, i ≤ j → x j = lZero := by
    intro j hj
    funext k
    unfold x vSub lSub lAdd lNeg lZero
    by_cases hji : j = i
    · subst hji
      rw [hb1.2.1, hb2.2.1]
      omega
    · rw [hb1.2.2.1 j (by omega), hb2.2.2.1 j (by omega)]
      rfl
  have hneg : ∀ j, isNegDeg (x j) := by
    intro j
    by_cases hji : j < i
    · exact isNegDeg_lAdd (b1 j) (lNeg (b2 j)) (hb1.2.2.2 j hji) (isNegDeg_lNeg (b2 j) (hb2.2.2.2 j hji))
    · rw [hvan j (by omega)]
      exact isNegDeg_lZero
  have hx0 := part2 barM i x htri hinv hvan hneg
  intro j
  funext k
  have h := congrFun (hx0 j) k
  unfold x vSub lSub lAdd lNeg lZero at h
  omega

private lemma part4 :
    (∀ x : Laurent × Laurent, barSL2 (barSL2 x) = x) ∧
    barSL2 (lOne, lZero) = (lOne, lZero) ∧
    barSL2 (lShift (-1) lOne, lOne) = (lShift (-1) lOne, lOne) ∧
    isNegDeg (lShift (-1) lOne) ∧
    (∀ p : Laurent, isNegDeg p → barSL2 (p, lOne) = (p, lOne) → p = lShift (-1) lOne) := by
  have hc1 : barSL2 (lShift (-1) lOne, lOne) = (lShift (-1) lOne, lOne) := by
    apply Prod.ext
    · funext k
      dsimp only [barSL2, lSub, lAdd, lNeg, lBar, lShift, lOne]
      by_cases h1 : k = -1
      · subst h1; decide
      · by_cases h2 : k = 1
        · subst h2; decide
        · have ha : ¬ (-k - -1 = 0) := by omega
          have hb : ¬ (-(k - -1) = 0) := by omega
          have hc : ¬ (-(k - 1) = 0) := by omega
          have hd : ¬ (k - -1 = 0) := by omega
          rw [if_neg ha, if_neg hb, if_neg hc, if_neg hd]
          rfl
    · exact lBar_lOne
  have hneg1 : isNegDeg (lShift (-1) lOne) := by
    intro k hk
    unfold lShift lOne
    have h : ¬ (k - -1 = 0) := by omega
    rw [if_neg h]
  refine ⟨?_, ?_, hc1, hneg1, ?_⟩
  · intro ⟨x0, x1⟩
    apply Prod.ext
    · funext k
      dsimp only [barSL2, lSub, lAdd, lNeg, lBar, lShift]
      have h1 : -(-k) = k := by omega
      have h2 : -(-k - -1) = k - 1 := by omega
      have h3 : -(-k - 1) = k - -1 := by omega
      have h4 : -(-(k - -1)) = k - -1 := by omega
      have h5 : -(-(k - 1)) = k - 1 := by omega
      rw [h1, h2, h3, h4, h5]
      omega
    · exact lBar_lBar x1
  · apply Prod.ext
    · funext k
      unfold barSL2 lAdd lSub lNeg lBar lShift lOne lZero
      dsimp
      by_cases hk : k = 0
      · subst hk; decide
      · have hnk : ¬ (-k = 0) := by omega
        rw [if_neg hnk, if_neg hk]
        rfl
    · funext k; rfl
  · intro p hp hfix
    let q : Laurent := lSub p (lShift (-1) lOne)
    have hqneg : isNegDeg q :=
      isNegDeg_lAdd p (lNeg (lShift (-1) lOne)) hp (isNegDeg_lNeg _ hneg1)
    have hqinv : isBarInv q := by
      funext k
      have h1 := congrFun (congrArg Prod.fst hfix) k
      have h2 := congrFun (congrArg Prod.fst hc1) k
      dsimp only [q, lSub, lAdd, lNeg, lBar, lShift]
      dsimp only [barSL2, lSub, lAdd, lNeg, lBar, lShift] at h1 h2
      omega
    have hq0 := isBarInv_isNegDeg_eq_zero q hqinv hqneg
    funext k
    have h := congrFun hq0 k
    unfold q lSub lAdd lNeg lZero at h
    omega

end OMA.S_mo_450345

theorem OMA.solution : type_of% @OMA.S_mo_450345.main := by
  open OMA.S_mo_450345 in
  exact ⟨⟨lBar_lBar, lBar_lAdd, lBar_lNeg, lBar_lOne, lBar_lShift,
          isNegDeg_lZero, isNegDeg_lAdd, isNegDeg_lNeg, isNegDeg_lShift,
          isBarInv_isNegDeg_eq_zero⟩,
         part2, part3, part4⟩
