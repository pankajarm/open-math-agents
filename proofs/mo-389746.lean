import OMAStatements.S_mo_389746

namespace OMA_mo_389746

open OMA.S_mo_389746

-- Helper lemmas on CantorWord

private lemma consBit_tailWord (w : CantorWord) : consBit (w 0) (tailWord w) = w := by
  funext n; cases n <;> rfl

private lemma tailWord_consBit (b : Bool) (w : CantorWord) : tailWord (consBit b w) = w := by
  funext n; rfl

-- Conjuncts 1 & 2: thompsonXInv and thompsonX are mutual inverses

private lemma thompsonX0_inv_left (w : CantorWord) : thompsonX0Inv (thompsonX0 w) = w := by
  unfold thompsonX0 thompsonX0Inv
  cases h0 : w 0
  · simp [consBit, tailWord_consBit, h0]
  · cases h1 : w 1
    · simp only [Bool.true_eq_false, ↓reduceIte, consBit, tailWord_consBit]
      funext n
      cases n with
      | zero => exact h0.symm
      | succ m =>
        cases m with
        | zero => exact h1.symm
        | succ k => rfl
    · simp only [Bool.true_eq_false, ↓reduceIte, tailWord, h1]
      funext n
      cases n with
      | zero => exact h0.symm
      | succ m => rfl

private lemma thompsonX0_inv_right (w : CantorWord) : thompsonX0 (thompsonX0Inv w) = w := by
  unfold thompsonX0 thompsonX0Inv
  cases h0 : w 0
  · cases h1 : w 1
    · simp only [↓reduceIte, tailWord, h1]
      funext n
      cases n with
      | zero => exact h0.symm
      | succ m => rfl
    · simp only [↓reduceIte, Bool.true_eq_false, consBit, tailWord_consBit]
      funext n
      cases n with
      | zero => exact h0.symm
      | succ m =>
        cases m with
        | zero => exact h1.symm
        | succ k => rfl
  · simp only [Bool.true_eq_false, ↓reduceIte, consBit, tailWord_consBit, h0]

private lemma c1 (n : Nat) (w : CantorWord) : thompsonXInv n (thompsonX n w) = w := by
  induction n generalizing w with
  | zero => exact thompsonX0_inv_left w
  | succ n ih =>
    unfold thompsonX thompsonXInv
    cases h0 : w 0
    · simp [h0]
    · simp only [↓reduceIte, consBit, tailWord_consBit, ih]
      funext m; cases m with
      | zero => exact h0.symm
      | succ k => rfl

private lemma c2 (n : Nat) (w : CantorWord) : thompsonX n (thompsonXInv n w) = w := by
  induction n generalizing w with
  | zero => exact thompsonX0_inv_right w
  | succ n ih =>
    unfold thompsonX thompsonXInv
    cases h0 : w 0
    · simp [h0]
    · simp only [↓reduceIte, consBit, tailWord_consBit, ih]
      funext m; cases m with
      | zero => exact h0.symm
      | succ k => rfl

-- Conjunct 3: Thompson's defining relations x_k⁻¹ ∘ x_n ∘ x_k = x_{n+1} for k < n

private lemma c3 (k n : Nat) (w : CantorWord) (hkn : k < n) :
    thompsonXInv k (thompsonX n (thompsonX k w)) = thompsonX (n + 1) w := by
  induction k generalizing n w with
  | zero =>
    cases n with
    | zero => omega
    | succ m =>
      cases h0 : w 0
      · simp [thompsonX, thompsonXInv, thompsonX0, thompsonX0Inv, consBit, tailWord_consBit, h0]
      · cases h1 : w 1
        · simp [thompsonX, thompsonXInv, thompsonX0, thompsonX0Inv, h0, h1, consBit, tailWord]
          funext i; cases i with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => exact h1.symm
            | succ l => rfl
        · simp [thompsonX, thompsonXInv, thompsonX0, thompsonX0Inv, h0, h1, tailWord, consBit]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases h0 : w 0
      · simp [thompsonX, thompsonXInv, h0]
      · simp only [thompsonX, thompsonXInv, h0, ↓reduceIte, consBit, tailWord_consBit]
        exact congrArg (consBit true) (ih m (tailWord w) (by omega))

-- Conjunct 4: x_0 and x_1 do not commute

private lemma c4 : ∃ w : CantorWord, thompsonX 0 (thompsonX 1 w) ≠ thompsonX 1 (thompsonX 0 w) := by
  let w : CantorWord := fun n => decide (n ≤ 1)
  refine ⟨w, fun h => ?_⟩
  have h0 := congrFun h 0
  have hl : thompsonX 0 (thompsonX 1 w) 0 = false := by decide
  have hr : thompsonX 1 (thompsonX 0 w) 0 = true := by decide
  rw [hl, hr] at h0
  exact Bool.false_ne_true h0

-- Conjuncts 5 & 6: embedLeft / embedRight

private lemma c5 (f g : CantorWord → CantorWord) (w : CantorWord) :
    embedLeft f (embedRight g w) = embedRight g (embedLeft f w) := by
  unfold embedLeft embedRight
  cases h0 : w 0 <;> simp [h0, consBit]

private lemma c6 (n : Nat) (w : CantorWord) :
    embedRight (thompsonX n) w = thompsonX (n + 1) w := rfl

-- Conjunct 7: commGen j and commGen k commute

private lemma c7 (j k : Nat) (w : CantorWord) :
    commGen j (commGen k w) = commGen k (commGen j w) := by
  unfold commGen
  induction j generalizing k w with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => exact c5 thompsonX0 (cylShift k' thompsonX0) w
  | succ j' ih =>
    cases k with
    | zero => exact (c5 thompsonX0 (cylShift j' thompsonX0) w).symm
    | succ k' =>
      cases h0 : w 0
      · simp [cylShift, embedRight, h0]
      · simp only [cylShift, embedRight, h0, ↓reduceIte, consBit, tailWord_consBit]
        exact congrArg (consBit true) (ih k' (tailWord w))

-- Conjunct 8: commGen k has infinite order

private lemma iterMap_embedLeft (f : CantorWord → CantorWord) (m : Nat) (u : CantorWord) :
    iterMap (embedLeft f) m (consBit false u) = consBit false (iterMap f m u) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterMap, ih, embedLeft, consBit, ↓reduceIte, tailWord_consBit]

private lemma iterMap_embedRight (f : CantorWord → CantorWord) (m : Nat) (u : CantorWord) :
    iterMap (embedRight f) m (consBit true u) = consBit true (iterMap f m u) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterMap, ih, embedRight, consBit, ↓reduceIte, tailWord_consBit]

private lemma iterMap_thompsonX0_zero (m : Nat) (u : CantorWord) (hu : u 0 = false) :
    iterMap thompsonX0 m u = fun n => if n < m then false else u (n - m) := by
  induction m with
  | zero => funext n; simp [iterMap]
  | succ m ih =>
    rw [iterMap, ih]
    unfold thompsonX0
    have h0 : (if 0 < m then false else u (0 - m)) = false := by
      cases m with
      | zero => simp [hu]
      | succ k => simp
    simp only [h0, ↓reduceIte]
    funext n
    cases n with
    | zero => simp [consBit]
    | succ k =>
      simp only [consBit]
      by_cases hk : k < m
      · have hk' : k + 1 < m + 1 := by omega
        simp [hk, hk']
      · have hk' : ¬ (k + 1 < m + 1) := by omega
        have hsub : k + 1 - (m + 1) = k - m := by omega
        simp [hk, hk', hsub]

private def wrapCyl : Nat → CantorWord → CantorWord
  | 0, x => consBit false x
  | r + 1, x => consBit true (wrapCyl r x)

private lemma wrapCyl_inj : ∀ (r : Nat) (x y : CantorWord), wrapCyl r x = wrapCyl r y → x = y
  | 0, _, _, h => by funext n; exact congrFun h (n + 1)
  | r + 1, x, y, h => wrapCyl_inj r x y (by funext n; exact congrFun h (n + 1))

private lemma c8 (k m : Nat) (hm : 0 < m) :
    ∃ w : CantorWord, iterMap (commGen k) m w ≠ w := by
  unfold commGen
  let u0 : CantorWord := fun n => decide (n ≥ 1)
  have hu0 : u0 0 = false := rfl
  have hiter : ∀ r : Nat, iterMap (cylShift r thompsonX0) m (wrapCyl r u0) =
      wrapCyl r (iterMap thompsonX0 m u0) := by
    intro r
    induction r with
    | zero => exact iterMap_embedLeft thompsonX0 m u0
    | succ r ih =>
      unfold cylShift wrapCyl
      rw [iterMap_embedRight, ih]
  have hne_u0 : iterMap thompsonX0 m u0 ≠ u0 := by
    rw [iterMap_thompsonX0_zero m u0 hu0]
    intro h
    have hm' := congrFun h m
    dsimp [u0] at hm'
    have h1 : decide (m ≥ 1) = true := by simp; omega
    simp [h1] at hm'
  refine ⟨wrapCyl k u0, ?_⟩
  rw [hiter k]
  intro heq
  exact hne_u0 (wrapCyl_inj k _ _ heq)

-- Conjuncts 9 & 10: leafCount = caretCount + 1, signedEdgeSum = 0

private lemma c9 (T : BinTree) : leafCount T = caretCount T + 1 := by
  induction T with
  | leaf => rfl
  | node l r ihl ihr => simp only [leafCount, caretCount, ihl, ihr]; omega

private lemma c10 (P : TreePair) : signedEdgeSum P = 0 := by
  unfold signedEdgeSum
  have h1 := c9 P.top
  have h2 := c9 P.bot
  have hb := P.balanced
  omega

-- Conjunct 11: caret stabilization invariants

private lemma leafCount_pos (T : BinTree) : 0 < leafCount T := by
  rw [c9 T]; omega

private lemma leafCount_expandLeaf (T : BinTree) (i : Nat) (hi : i < leafCount T) :
    leafCount (expandLeaf T i) = leafCount T + 1 := by
  induction T generalizing i with
  | leaf =>
    cases i with
    | zero => rfl
    | succ _ => simp [leafCount] at hi
  | node l r ihl ihr =>
    unfold expandLeaf
    by_cases h : i < leafCount l
    · simp only [h, ↓reduceIte, leafCount, ihl i h]; omega
    · simp only [h, ↓reduceIte, leafCount]
      have hr : i - leafCount l < leafCount r := by simp [leafCount] at hi; omega
      rw [ihr (i - leafCount l) hr]; omega

private lemma leftDepth_expandLeaf (T : BinTree) (i : Nat) (hi : i < leafCount T) :
    leftDepth (expandLeaf T i) = leftDepth T + if i = 0 then 1 else 0 := by
  induction T generalizing i with
  | leaf =>
    cases i with
    | zero => rfl
    | succ _ => simp [leafCount] at hi
  | node l r ihl _ =>
    unfold expandLeaf
    by_cases h : i < leafCount l
    · simp only [h, ↓reduceIte, leftDepth, ihl i h]; omega
    · have hne : i ≠ 0 := by have := leafCount_pos l; omega
      simp only [h, hne, ↓reduceIte, leftDepth]; omega

private lemma rightDepth_expandLeaf (T : BinTree) (i : Nat) (hi : i < leafCount T) :
    rightDepth (expandLeaf T i) = rightDepth T + if i + 1 = leafCount T then 1 else 0 := by
  induction T generalizing i with
  | leaf =>
    cases i with
    | zero => rfl
    | succ _ => simp [leafCount] at hi
  | node l r _ ihr =>
    unfold expandLeaf
    by_cases h : i < leafCount l
    · have hne : i + 1 ≠ leafCount (BinTree.node l r) := by
        simp only [leafCount]; have := leafCount_pos r; omega
      simp only [h, hne, ↓reduceIte, rightDepth]; omega
    · have hr : i - leafCount l < leafCount r := by simp [leafCount] at hi; omega
      have hiff : (i - leafCount l + 1 = leafCount r) ↔ (i + 1 = leafCount (BinTree.node l r)) := by
        simp only [leafCount]; omega
      simp only [h, ↓reduceIte, rightDepth, ihr (i - leafCount l) hr, hiff]; omega

private lemma depthList_length (T : BinTree) : (depthList T).length = leafCount T := by
  induction T with
  | leaf => rfl
  | node l r ihl ihr => simp [depthList, leafCount, ihl, ihr]

private lemma list_getD_append {α : Type} (l1 l2 : List α) (d : α) (j : Nat) :
    (l1 ++ l2).getD j d = if j < l1.length then l1.getD j d else l2.getD (j - l1.length) d := by
  induction l1 generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ k =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons,
        Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
      exact ih k

private lemma list_getD_map_succ (l : List Nat) (j : Nat) (hj : j < l.length) :
    (l.map (· + 1)).getD j 0 = l.getD j 0 + 1 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ k =>
      simp only [List.getD_cons_succ]
      exact ih k (by simp at hj; omega)

private lemma list_getD_eq_default {α : Type} (l : List α) (d : α) (j : Nat) (hj : l.length ≤ j) :
    l.getD j d = d := by
  induction l generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp at hj
    | succ k =>
      simp only [List.getD_cons_succ]
      exact ih k (by simp at hj; omega)

private lemma depthList_expandLeaf_getD (T : BinTree) (i : Nat) (hi : i < leafCount T) (j : Nat) :
    (depthList (expandLeaf T i)).getD j 0 =
      if j < i then (depthList T).getD j 0
      else if j ≤ i + 1 then (depthList T).getD i 0 + 1
      else (depthList T).getD (j - 1) 0 := by
  induction T generalizing i j with
  | leaf =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ m => rfl
    | succ _ => simp [leafCount] at hi
  | node l r ihl ihr =>
    unfold expandLeaf
    by_cases h : i < leafCount l
    · simp only [h, ↓reduceIte, depthList, list_getD_append, List.length_map, depthList_length,
        leafCount_expandLeaf l i h]
      by_cases hj : j < leafCount l + 1
      · have hjl : j < (depthList (expandLeaf l i)).length := by rw [depthList_length, leafCount_expandLeaf l i h]; exact hj
        rw [if_pos hj, list_getD_map_succ _ _ hjl, ihl i h j]
        by_cases hji : j < i
        · have hj' : j < leafCount l := by omega
          simp only [hji, hj', ↓reduceIte, list_getD_map_succ _ _ (by rw [depthList_length]; exact hj')]
        · by_cases hji1 : j ≤ i + 1
          · simp only [hji, hji1, ↓reduceIte, list_getD_map_succ _ _ (by rw [depthList_length]; exact h)]
          · have hj1 : j - 1 < leafCount l := by omega
            simp only [hji, hji1, hj1, ↓reduceIte, list_getD_map_succ _ _ (by rw [depthList_length]; exact hj1)]
      · have hji : ¬ (j < i) := by omega
        have hji1 : ¬ (j ≤ i + 1) := by omega
        have hj1 : ¬ (j - 1 < leafCount l) := by omega
        have hsub : j - (leafCount l + 1) = j - 1 - leafCount l := by omega
        rw [if_neg hj, if_neg hji, if_neg hji1, if_neg hj1, hsub]
    · simp only [h, ↓reduceIte, depthList, list_getD_append, List.length_map, depthList_length]
      have hr : i - leafCount l < leafCount r := by simp [leafCount] at hi; omega
      by_cases hj : j < leafCount l
      · have hji : j < i := by omega
        rw [if_pos hj, if_pos hji, if_pos hj]
      · rw [if_neg hj]
        by_cases hjr : j - leafCount l < leafCount r + 1
        · have hjr' : j - leafCount l < (depthList (expandLeaf r (i - leafCount l))).length := by
            rw [depthList_length, leafCount_expandLeaf r _ hr]; exact hjr
          rw [list_getD_map_succ _ _ hjr', ihr (i - leafCount l) hr (j - leafCount l)]
          by_cases hji : j < i
          · have h1 : j - leafCount l < i - leafCount l := by omega
            have hjr0 : j - leafCount l < (depthList r).length := by rw [depthList_length]; omega
            rw [if_pos h1, if_pos hji, if_neg hj, list_getD_map_succ _ _ hjr0]
          · by_cases hji1 : j ≤ i + 1
            · have h1 : ¬ (j - leafCount l < i - leafCount l) := by omega
              have h2 : j - leafCount l ≤ i - leafCount l + 1 := by omega
              have hir0 : i - leafCount l < (depthList r).length := by rw [depthList_length]; exact hr
              rw [if_neg h1, if_pos h2, if_neg hji, if_pos hji1, list_getD_map_succ _ _ hir0]
            · have h1 : ¬ (j - leafCount l < i - leafCount l) := by omega
              have h2 : ¬ (j - leafCount l ≤ i - leafCount l + 1) := by omega
              have hj1 : ¬ (j - 1 < leafCount l) := by omega
              have hsub : j - leafCount l - 1 = j - 1 - leafCount l := by omega
              have hjr1 : j - 1 - leafCount l < (depthList r).length := by rw [depthList_length]; omega
              rw [if_neg h1, if_neg h2, if_neg hji, if_neg hji1, if_neg hj1, hsub, list_getD_map_succ _ _ hjr1]
        · have hji : ¬ (j < i) := by omega
          have hji1 : ¬ (j ≤ i + 1) := by omega
          have hj1 : ¬ (j - 1 < leafCount l) := by omega
          have hlen1 : ((depthList (expandLeaf r (i - leafCount l))).map (· + 1)).length ≤ j - leafCount l := by
            rw [List.length_map, depthList_length, leafCount_expandLeaf r _ hr]; omega
          have hlen2 : ((depthList r).map (· + 1)).length ≤ j - 1 - leafCount l := by
            rw [List.length_map, depthList_length]; omega
          rw [list_getD_eq_default _ _ _ hlen1, if_neg hji, if_neg hji1, if_neg hj1, list_getD_eq_default _ _ _ hlen2]

private lemma c11 (P : TreePair) (i : Nat) (hi : i < leafCount P.top) :
    leafCount (stabilize P i hi).top = leafCount P.top + 1 ∧
    leftSlope (stabilize P i hi) = leftSlope P ∧
    rightSlope (stabilize P i hi) = rightSlope P ∧
    (depthParityAligned P → depthParityAligned (stabilize P i hi)) := by
  have hi_bot : i < leafCount P.bot := P.balanced ▸ hi
  refine ⟨leafCount_expandLeaf P.top i hi, ?_, ?_, ?_⟩
  · unfold leftSlope stabilize
    dsimp only
    rw [leftDepth_expandLeaf P.top i hi, leftDepth_expandLeaf P.bot i hi_bot]
    omega
  · unfold rightSlope stabilize
    dsimp only
    rw [rightDepth_expandLeaf P.top i hi, rightDepth_expandLeaf P.bot i hi_bot, P.balanced]
    omega
  · intro hal j
    unfold stabilize; dsimp only
    rw [depthList_expandLeaf_getD P.top i hi j, depthList_expandLeaf_getD P.bot i hi_bot j]
    by_cases hji : j < i
    · simp only [hji, ↓reduceIte]; exact hal j
    · by_cases hji1 : j ≤ i + 1
      · simp only [hji, hji1, ↓reduceIte]
        have := hal i; omega
      · simp only [hji, hji1, ↓reduceIte]; exact hal (j - 1)

-- Conjunct 12: Surjectivity of (leftSlope, rightSlope) onto Int × Int

private def leftComb : Nat → BinTree
  | 0 => BinTree.leaf
  | k + 1 => BinTree.node (leftComb k) BinTree.leaf

private def rightComb : Nat → BinTree
  | 0 => BinTree.leaf
  | k + 1 => BinTree.node BinTree.leaf (rightComb k)

private lemma leafCount_leftComb (k : Nat) : leafCount (leftComb k) = k + 1 := by
  induction k with | zero => rfl | succ k ih => simp [leftComb, leafCount, ih]

private lemma leafCount_rightComb (k : Nat) : leafCount (rightComb k) = k + 1 := by
  induction k with | zero => rfl | succ k ih => simp [rightComb, leafCount, ih]; omega

private lemma leftDepth_leftComb (k : Nat) : leftDepth (leftComb k) = k := by
  induction k with | zero => rfl | succ k ih => simp [leftComb, leftDepth, ih]; omega

private lemma rightDepth_rightComb (k : Nat) : rightDepth (rightComb k) = k := by
  induction k with | zero => rfl | succ k ih => simp [rightComb, rightDepth, ih]; omega

private lemma c12 (a b : Int) : ∃ P : TreePair, leftSlope P = a ∧ rightSlope P = b := by
  let l1 := a.toNat
  let l2 := (-a).toNat
  let r1 := b.toNat
  let r2 := (-b).toNat
  let m1 := l2 + r2
  let m2 := l1 + r1
  let top := BinTree.node (BinTree.node (leftComb l1) (leftComb m1)) (rightComb r1)
  let bot := BinTree.node (BinTree.node (leftComb l2) (leftComb m2)) (rightComb r2)
  have hbal : leafCount top = leafCount bot := by
    simp only [top, bot, leafCount, leafCount_leftComb, leafCount_rightComb, m1, m2]; omega
  refine ⟨⟨top, bot, hbal⟩, ?_, ?_⟩
  · unfold leftSlope; dsimp only [top, bot, leftDepth]
    rw [leftDepth_leftComb, leftDepth_leftComb]
    dsimp [l1, l2]; omega
  · unfold rightSlope; dsimp only [top, bot, rightDepth]
    rw [rightDepth_rightComb, rightDepth_rightComb]
    dsimp [r1, r2]; omega

end OMA_mo_389746

theorem OMA.solution : type_of% @OMA.S_mo_389746.main :=
  ⟨OMA_mo_389746.c1, OMA_mo_389746.c2, OMA_mo_389746.c3, OMA_mo_389746.c4,
   OMA_mo_389746.c5, OMA_mo_389746.c6, OMA_mo_389746.c7, OMA_mo_389746.c8,
   OMA_mo_389746.c9, OMA_mo_389746.c10, OMA_mo_389746.c11, OMA_mo_389746.c12⟩
