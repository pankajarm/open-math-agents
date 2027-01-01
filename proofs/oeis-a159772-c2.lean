import OMAStatements.S_oeis_a159772_c2
import Mathlib

namespace OMA.P_oeis_a159772_c2

open OMA.S_oeis_a159772_c2 PowerSeries

open BTree

/-- The height of a tree. -/
def height : BTree → ℕ
  | leaf => 0
  | node l r => max (height l) (height r) + 1

lemma leaves_pos (t : BTree) : 1 ≤ t.leaves := by
  cases t with
  | leaf => simp [BTree.leaves]
  | node l r =>
    have := leaves_pos l
    simp only [BTree.leaves]
    omega

lemma height_lt (t : BTree) : height t < t.leaves := by
  induction t with
  | leaf => simp [height, BTree.leaves]
  | node l r ihl ihr =>
    simp only [height, BTree.leaves]
    have := leaves_pos l
    have := leaves_pos r
    rcases le_total (height l) (height r) with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega

/-- All trees of height at most `k`. -/
def tl : ℕ → Finset BTree
  | 0 => {leaf}
  | k + 1 => insert leaf (((tl k) ×ˢ (tl k)).image (fun p => node p.1 p.2))

lemma mem_tl : ∀ (k : ℕ) (t : BTree), t ∈ tl k ↔ height t ≤ k
  | 0, leaf => by simp [tl, height]
  | 0, node l r => by simp [tl, height]
  | k + 1, leaf => by simp [tl, height]
  | k + 1, node l r => by simp [tl, height, mem_tl k]

/-- All trees with `n` leaves. -/
def Tn (n : ℕ) : Finset BTree := (tl n).filter (fun t => t.leaves = n)

lemma mem_Tn (n : ℕ) (t : BTree) : t ∈ Tn n ↔ t.leaves = n := by
  simp only [Tn, Finset.mem_filter, mem_tl, and_iff_right_iff_imp]
  intro h
  have := height_lt t
  omega

/-- The length of the left chain of internal vertices from the root. -/
def lch : BTree → ℕ
  | leaf => 0
  | node l _ => lch l + 1

/-- No vertex has a right child with a left chain of length four or more. -/
def Av : BTree → Prop
  | leaf => True
  | node l r => Av l ∧ Av r ∧ lch r ≤ 3

/-- The left chain of `k` internal vertices, each with a leaf as right child. -/
def chain : ℕ → BTree
  | 0 => leaf
  | k + 1 => node (chain k) leaf

lemma matches_chain : ∀ (k : ℕ) (r : BTree), Matches (chain k) r ↔ k ≤ lch r
  | 0, r => by simp [chain, Matches]
  | k + 1, leaf => by simp [chain, Matches, lch]
  | k + 1, node x y => by
    simp only [chain, Matches, matches_chain k x, lch, and_true]
    omega

lemma matches_pat (t : BTree) : Matches pat t ↔ ∃ l r, t = node l r ∧ 4 ≤ lch r := by
  have hp : pat = node leaf (chain 4) := rfl
  rw [hp]
  rcases t with _ | ⟨l, r⟩
  · simp [Matches]
  · simp [Matches, matches_chain]

lemma avoid_iff (t : BTree) : ¬ Contains pat t ↔ Av t := by
  induction t with
  | leaf => simp [Contains, Av, matches_pat]
  | node l r ihl ihr =>
    simp only [Contains, Av, not_or, ihl, ihr, matches_pat]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, h3, ?_⟩
      by_contra h
      exact h1 ⟨l, r, rfl, by omega⟩
    · rintro ⟨h2, h3, h4⟩
      refine ⟨?_, h2, h3⟩
      rintro ⟨l', r', he, h⟩
      simp only [node.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      omega

open Classical in
lemma card_node (n : ℕ) (P R : BTree → Prop) [DecidablePred P] [DecidablePred R] :
    ((Tn n).filter (fun t => ∃ l r, t = node l r ∧ P l ∧ R r)).card =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((Tn ij.1).filter P).card * ((Tn ij.2).filter R).card := by
  have e : (Tn n).filter (fun t => ∃ l r, t = node l r ∧ P l ∧ R r) =
      (Finset.HasAntidiagonal.antidiagonal n).biUnion (fun ij =>
        (((Tn ij.1).filter P) ×ˢ ((Tn ij.2).filter R)).image (fun p => node p.1 p.2)) := by
    ext t
    simp only [Finset.mem_filter, mem_Tn, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
      Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · rintro ⟨hn, l, r, rfl, hl, hr⟩
      exact ⟨(l.leaves, r.leaves), hn, (l, r), ⟨⟨rfl, hl⟩, ⟨rfl, hr⟩⟩, rfl⟩
    · rintro ⟨ij, hij, ⟨l, r⟩, ⟨⟨hl1, hl⟩, ⟨hr1, hr⟩⟩, rfl⟩
      refine ⟨?_, l, r, rfl, hl, hr⟩
      simp only [BTree.leaves]
      simp only at hl1 hr1
      omega
  rw [e, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun ij _ => ?_)
    rw [Finset.card_image_of_injective, Finset.card_product]
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [node.injEq] at h
    rw [h.1, h.2]
  · intro ij hij ij' hij' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, mem_Tn] at h1 h2
    obtain ⟨⟨l, r⟩, ⟨⟨hl1, -⟩, ⟨hr1, -⟩⟩, rfl⟩ := h1
    obtain ⟨⟨l', r'⟩, ⟨⟨hl1', -⟩, ⟨hr1', -⟩⟩, he⟩ := h2
    simp only [node.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    apply hne
    simp only at hl1 hr1 hl1' hr1'
    exact Prod.ext (hl1.symm.trans hl1') (hr1.symm.trans hr1')

lemma card_split (n : ℕ) (Q : BTree → Prop) [DecidablePred Q] :
    ((Tn n).filter Q).card = (if n = 1 ∧ Q leaf then 1 else 0) +
      ((Tn n).filter (fun t => Q t ∧ t ≠ leaf)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := (Tn n).filter Q) (p := fun t => t = leaf),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  by_cases h : n = 1 ∧ Q leaf
  · rw [if_pos h]
    rw [Finset.card_eq_one]
    refine ⟨leaf, ?_⟩
    ext t
    simp only [Finset.mem_filter, mem_Tn, Finset.mem_singleton]
    constructor
    · exact fun h' => h'.2.2
    · rintro rfl
      exact ⟨by simp [BTree.leaves, h.1], h.2, rfl⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro t ht ⟨hq, rfl⟩
    rw [mem_Tn] at ht
    exact h ⟨by simpa [BTree.leaves] using ht.symm, hq⟩

open Classical in
/-- The number of avoiding trees with `n` leaves and left chain at most `k`. -/
noncomputable def cP (k n : ℕ) : ℕ := ((Tn n).filter (fun t => Av t ∧ lch t ≤ k)).card

open Classical in
/-- The number of avoiding trees with `n` leaves. -/
noncomputable def cF (n : ℕ) : ℕ := ((Tn n).filter Av).card

lemma cP_zero (n : ℕ) : cP 0 n = if n = 1 then 1 else 0 := by
  classical
  rw [cP, card_split]
  have e : (Tn n).filter (fun t => (Av t ∧ lch t ≤ 0) ∧ t ≠ leaf) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro t _
    cases t with
    | leaf => simp
    | node l r => simp [lch]
  rw [e, Finset.card_empty, add_zero]
  simp [Av, lch]

lemma cP_succ (k n : ℕ) : cP (k + 1) n = (if n = 1 then 1 else 0) +
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cP k ij.1 * cP 3 ij.2 := by
  classical
  rw [cP, card_split]
  have e : (Tn n).filter (fun t => (Av t ∧ lch t ≤ k + 1) ∧ t ≠ leaf) = (Tn n).filter
      (fun t => ∃ l r, t = node l r ∧ (Av l ∧ lch l ≤ k) ∧ (Av r ∧ lch r ≤ 3)) := by
    refine Finset.filter_congr (fun t _ => ?_)
    cases t with
    | leaf => simp
    | node l r =>
      simp only [Av, lch, ne_eq, reduceCtorEq, not_false_eq_true, and_true, node.injEq]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨l, r, ⟨rfl, rfl⟩, ⟨h1, by omega⟩, h2, h3⟩
      · rintro ⟨l', r', ⟨rfl, rfl⟩, ⟨h1, h4⟩, h2, h3⟩
        exact ⟨⟨h1, h2, h3⟩, by omega⟩
  rw [e, card_node]
  simp [Av, lch, cP]

lemma cF_eq (n : ℕ) : cF n = (if n = 1 then 1 else 0) +
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cF ij.1 * cP 3 ij.2 := by
  classical
  rw [cF, card_split]
  have e : (Tn n).filter (fun t => Av t ∧ t ≠ leaf) = (Tn n).filter
      (fun t => ∃ l r, t = node l r ∧ Av l ∧ (Av r ∧ lch r ≤ 3)) := by
    refine Finset.filter_congr (fun t _ => ?_)
    cases t with
    | leaf => simp
    | node l r =>
      simp only [Av, ne_eq, reduceCtorEq, not_false_eq_true, and_true, node.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨l, r, ⟨rfl, rfl⟩, h1, h2, h3⟩
      · rintro ⟨l', r', ⟨rfl, rfl⟩, h1, h2, h3⟩
        exact ⟨h1, h2, h3⟩
  rw [e, card_node]
  simp [Av, cP, cF]

/-- The g.f. of `cP k`. -/
noncomputable def SP (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => (cP k n : ℚ))

/-- The g.f. of `cF`. -/
noncomputable def SF : ℚ⟦X⟧ := PowerSeries.mk (fun n => (cF n : ℚ))

lemma SP_zero : SP 0 = X := by
  ext n
  rw [SP, coeff_mk, cP_zero, coeff_X]
  split_ifs <;> simp

lemma SP_succ (k : ℕ) : SP (k + 1) = X + SP k * SP 3 := by
  ext n
  rw [SP, coeff_mk, cP_succ, map_add, coeff_X, coeff_mul]
  push_cast
  simp only [SP, coeff_mk]
  all_goals (split_ifs <;> simp)

lemma SF_eq : SF = X + SF * SP 3 := by
  ext n
  rw [SF, coeff_mk, cF_eq, map_add, coeff_X, coeff_mul]
  push_cast
  simp only [SP, SF, coeff_mk]
  all_goals (split_ifs <;> simp)

lemma one_sub_ne (E : ℚ⟦X⟧) : (1 - X * E : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma SF_gf (T G : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T ^ 2 + X ^ 3 * T ^ 3)
    (hG : G * (1 - X * T) = X) : SF = G := by
  set B := SP 3 with hBdef
  have h1 := SP_succ 0
  have h2 := SP_succ 1
  have h3 := SP_succ 2
  rw [SP_zero] at h1
  have hB : B = X * (1 + B + B ^ 2 + B ^ 3) := by
    rw [hBdef]
    linear_combination h3 + SP 3 * h2 + SP 3 ^ 2 * h1
  have hz : (B - X * T) * (1 - X * (1 + B + X * T + B ^ 2 + B * (X * T) + (X * T) ^ 2)) = 0 := by
    linear_combination hB - X * hT
  have hBT : B = X * T := by
    rcases mul_eq_zero.1 hz with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (one_sub_ne _)
  have hF := SF_eq
  rw [← hBdef, hBT] at hF
  have : (SF - G) * (1 - X * T) = 0 := by linear_combination hF - hG
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (one_sub_ne _)

open Classical in
lemma a_eq (n : ℕ) : a n = cF n := by
  have hs : ∀ t : BTree, (t.leaves = n ∧ ¬ Contains pat t) ↔ t ∈ (Tn n).filter Av := by
    intro t
    rw [Finset.mem_filter, mem_Tn, avoid_iff]
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight hs), Nat.card_eq_fintype_card, Fintype.card_coe,
    cF]

-- The former edition's proof by @ivillar, for the coefficients of G (its statement, its proof;
-- its helper `dnum` renamed `pdnum`, now public).
theorem pdnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem par_rec : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T ^ 2 + X ^ 3 * T ^ 3 →
    G * (1 - X * T) = X →
    ∀ n : ℕ, 6 ≤ n →
      (6 - 10 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * coeff n G + (-177 + 172 * (n : ℚ) - 43 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (1644 - 1064 * (n : ℚ) + 176 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-5928 + 2864 * (n : ℚ) - 344 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (6624 - 2784 * (n : ℚ) + 288 * (n : ℚ) ^ 2) * coeff (n - 4) G + (-3072 + 1280 * (n : ℚ) - 128 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (21504 - 6656 * (n : ℚ) + 512 * (n : ℚ) ^ 2) * coeff (n - 6) G = 0 := by
  intro T G hT hG n hn
  have hP : (1 - 4*X)*G^3 +
      (X*(6*X - 1))*G^2 +
      (-4*X^3)*G +
      (X^4) = 0 := by
    linear_combination X*G^3*hT +
      (G^2-X*(G^2+(G-X+X*G*T)*G+(G-X)^2+(G-X)*X*G*T+(X*G*T)^2))*hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((-3*(4*X - 1))*G^2 +
      (2*X*(6*X - 1))*G +
      (-4*X^3) : ℚ⟦X⟧) ≠ 0 := by
    let H := 1 + T*G
    have hg : G = X*H := by dsimp [H]; linear_combination hG
    have h0 : constantCoeff G = 0 := by rw [hg]; simp
    rw [show ((-3*(4*X - 1))*G^2 + (2*X*(6*X - 1))*G + (-4*X^3) : ℚ⟦X⟧) =
        X^2*((3-12*X)*H^2+(12*X-2)*H-4*X) by rw [hg]; ring]
    refine mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_
    intro h
    have hc := congrArg constantCoeff h
    norm_num [H, h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, pdnum] at dp
  have r : X^2*(16*X^3 + 8*X^2 + 11*X - 4) * derivative ℚ G =
      (2*(8*X^2 - 4*X + 1))*G^2 +
      (2*X*(8*X^3 - 6*X^2 + 6*X - 3))*G +
      (X^3*(8*X + 1)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X^2*(16*X^3 + 8*X^2 + 11*X - 4)) * dp -
      (2*(24*G*X^2 - 12*G*X + 3*G + 32*X^4 + 20*X^2 - 8*X)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, pdnum] at dr
  have ode : (512*X^8 - 128*X^7 + 288*X^6 - 344*X^5 + 176*X^4 - 43*X^3 + 4*X^2) * derivative ℚ (derivative ℚ G) +
      (-128*X^6 - 192*X^5 + 456*X^4 - 184*X^3 + 43*X^2 - 6*X) * derivative ℚ G +
      (128*X^5 + 96*X^4 - 432*X^3 + 220*X^2 - 48*X + 6) * G =
      -32*X^5 + 24*X^4 + 12*X^3 - 3*X^2 := by
    have hq : (16*X^3 + 8*X^2 + 11*X - 4 : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 X_ne_zero) hq)
    linear_combination
      (X^2*(4*X - 1)*(8*X^2 - 4*X + 1)*(16*X^3 + 8*X^2 + 11*X - 4)) * dr +
      (4*(256*G*X^5 - 320*G*X^4 + 192*G*X^3 - 64*G*X^2 + 12*G*X - G - 512*X^7 - 80*X^5 + 184*X^4 - 89*X^3 +
        20*X^2 - 2*X)) * r +
      (-8*(8*X^2 - 4*X + 1)^3) * hP
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero,
      coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e

theorem core_result : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T ^ 2 + X ^ 3 * T ^ 3 →
    G * (1 - X * T) = X →
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 6 ≤ n →
      (6 - 10 * (n : ℚ) + 4 * (n : ℚ) ^ 2) * (a n : ℚ) + (-177 + 172 * (n : ℚ) - 43 * (n : ℚ) ^ 2) * (a (n - 1) : ℚ) +
        (1644 - 1064 * (n : ℚ) + 176 * (n : ℚ) ^ 2) * (a (n - 2) : ℚ) + (-5928 + 2864 * (n : ℚ) - 344 * (n : ℚ) ^ 2) * (a (n - 3) : ℚ) +
        (6624 - 2784 * (n : ℚ) + 288 * (n : ℚ) ^ 2) * (a (n - 4) : ℚ) + (-3072 + 1280 * (n : ℚ) - 128 * (n : ℚ) ^ 2) * (a (n - 5) : ℚ) +
        (21504 - 6656 * (n : ℚ) + 512 * (n : ℚ) ^ 2) * (a (n - 6) : ℚ) = 0) := by
  intro T G hT hG
  have hc : ∀ n : ℕ, (a n : ℚ) = coeff n G := fun n => by
    rw [a_eq, ← SF_gf T G hT hG, SF, coeff_mk]
  refine ⟨hc, fun n hn => ?_⟩
  simp only [hc]
  exact par_rec T G hT hG n hn

end OMA.P_oeis_a159772_c2

open OMA.S_oeis_a159772_c2 OMA.P_oeis_a159772_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a159772_c2.main := core_result
