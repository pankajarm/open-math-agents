import OMAStatements.S_oeis_a159769_c2
import Mathlib

namespace OMA.P_oeis_a159769_c2

open OMA.S_oeis_a159769_c2 PowerSeries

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

/-- The left child is a node. -/
def LI : BTree → Prop
  | leaf => False
  | node l _ => l ≠ leaf

/-- The right child is a node. -/
def RI : BTree → Prop
  | leaf => False
  | node _ r => r ≠ leaf

/-- No vertex has both a left child with a left node child and a right child with a right node
child. -/
def Av : BTree → Prop
  | leaf => True
  | node l r => Av l ∧ Av r ∧ ¬ (LI l ∧ RI r)

lemma matches_L (l : BTree) : Matches (node (node leaf leaf) leaf) l ↔ LI l := by
  cases l with
  | leaf => simp [Matches, LI]
  | node x y =>
    cases x with
    | leaf => simp [Matches, LI]
    | node u v => simp [Matches, LI]

lemma matches_R (r : BTree) : Matches (node leaf (node leaf leaf)) r ↔ RI r := by
  cases r with
  | leaf => simp [Matches, RI]
  | node x y =>
    cases y with
    | leaf => simp [Matches, RI]
    | node u v => simp [Matches, RI]

lemma matches_pat (t : BTree) : Matches pat t ↔ ∃ l r, t = node l r ∧ LI l ∧ RI r := by
  have hp : pat = node (node (node leaf leaf) leaf) (node leaf (node leaf leaf)) := rfl
  rw [hp]
  cases t with
  | leaf => simp [Matches]
  | node l r => simp only [Matches, matches_L, matches_R, node.injEq]; constructor
                · exact fun h => ⟨l, r, ⟨rfl, rfl⟩, h⟩
                · rintro ⟨l', r', ⟨rfl, rfl⟩, h⟩
                  exact h

lemma avoid_iff (t : BTree) : ¬ Contains pat t ↔ Av t := by
  induction t with
  | leaf => simp [Contains, Av, matches_pat]
  | node l r ihl ihr =>
    simp only [Contains, Av, not_or, ihl, ihr, matches_pat]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h3, fun h => h1 ⟨l, r, rfl, h⟩⟩
    · rintro ⟨h2, h3, h4⟩
      refine ⟨?_, h2, h3⟩
      rintro ⟨l', r', he, h⟩
      simp only [node.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h4 h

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
lemma card_bad (n : ℕ) (P R Bl Br : BTree → Prop) [DecidablePred P] [DecidablePred R]
    [DecidablePred Bl] [DecidablePred Br] :
    ((Tn n).filter (fun t => ∃ l r, t = node l r ∧ P l ∧ R r ∧ ¬ (Bl l ∧ Br r))).card +
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((Tn ij.1).filter (fun t => P t ∧ Bl t)).card * ((Tn ij.2).filter (fun t => R t ∧ Br t)).card =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((Tn ij.1).filter P).card * ((Tn ij.2).filter R).card := by
  rw [← card_node, ← card_node, ← Finset.card_filter_add_card_filter_not
    (s := (Tn n).filter (fun t => ∃ l r, t = node l r ∧ P l ∧ R r))
    (p := fun t => ∃ l r, t = node l r ∧ Bl l ∧ Br r), Finset.filter_filter, Finset.filter_filter,
    add_comm]
  congr 2
  all_goals
    refine Finset.filter_congr (fun t _ => ?_)
    cases t with
    | leaf => simp
    | node l r =>
      simp
      try tauto

open Classical in
/-- Avoiding trees. -/
noncomputable def cF (n : ℕ) : ℕ := ((Tn n).filter Av).card

open Classical in
/-- Avoiding trees that are nodes. -/
noncomputable def cN (n : ℕ) : ℕ := ((Tn n).filter (fun t => Av t ∧ t ≠ leaf)).card

open Classical in
/-- Avoiding trees whose left child is a node. -/
noncomputable def cA (n : ℕ) : ℕ := ((Tn n).filter (fun t => Av t ∧ LI t)).card

open Classical in
/-- Avoiding trees whose right child is a node. -/
noncomputable def cB (n : ℕ) : ℕ := ((Tn n).filter (fun t => Av t ∧ RI t)).card

lemma cF_eq (n : ℕ) : cF n = (if n = 1 then 1 else 0) + cN n := by
  classical
  rw [cF, card_split, cN]
  simp [Av]

lemma LI_ne (t : BTree) (h : LI t) : t ≠ leaf := by
  rintro rfl
  exact h

lemma RI_ne (t : BTree) (h : RI t) : t ≠ leaf := by
  rintro rfl
  exact h

lemma cN_eq (n : ℕ) : cN n + ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cA ij.1 * cB ij.2 =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cF ij.1 * cF ij.2 := by
  classical
  have e : (Tn n).filter (fun t => Av t ∧ t ≠ leaf) = (Tn n).filter
      (fun t => ∃ l r, t = node l r ∧ Av l ∧ Av r ∧ ¬ (LI l ∧ RI r)) := by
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
  have h := card_bad n Av Av LI RI
  simp only [cN, cA, cB, cF]
  rw [e]
  exact h

lemma cA_eq (n : ℕ) : cA n + ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cA ij.1 * cB ij.2 =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cN ij.1 * cF ij.2 := by
  classical
  have e : (Tn n).filter (fun t => Av t ∧ LI t) = (Tn n).filter
      (fun t => ∃ l r, t = node l r ∧ (Av l ∧ l ≠ leaf) ∧ Av r ∧ ¬ (LI l ∧ RI r)) := by
    refine Finset.filter_congr (fun t _ => ?_)
    cases t with
    | leaf => simp [LI]
    | node l r =>
      simp only [Av, LI, node.injEq]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨l, r, ⟨rfl, rfl⟩, ⟨h1, h4⟩, h2, h3⟩
      · rintro ⟨l', r', ⟨rfl, rfl⟩, ⟨h1, h4⟩, h2, h3⟩
        exact ⟨⟨h1, h2, h3⟩, h4⟩
  have e2 : ∀ m, (Tn m).filter (fun t => (Av t ∧ t ≠ leaf) ∧ LI t) =
      (Tn m).filter (fun t => Av t ∧ LI t) := fun m =>
    Finset.filter_congr (fun t _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, LI_ne t h.2⟩, h.2⟩⟩)
  have h := card_bad n (fun t => Av t ∧ t ≠ leaf) Av LI RI
  simp only [e2] at h
  simp only [cN, cA, cB, cF]
  rw [e]
  exact h

lemma cB_eq (n : ℕ) : cB n + ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cA ij.1 * cB ij.2 =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, cF ij.1 * cN ij.2 := by
  classical
  have e : (Tn n).filter (fun t => Av t ∧ RI t) = (Tn n).filter
      (fun t => ∃ l r, t = node l r ∧ Av l ∧ (Av r ∧ r ≠ leaf) ∧ ¬ (LI l ∧ RI r)) := by
    refine Finset.filter_congr (fun t _ => ?_)
    cases t with
    | leaf => simp [RI]
    | node l r =>
      simp only [Av, RI, node.injEq]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨l, r, ⟨rfl, rfl⟩, h1, ⟨h2, h4⟩, h3⟩
      · rintro ⟨l', r', ⟨rfl, rfl⟩, h1, ⟨h2, h4⟩, h3⟩
        exact ⟨⟨h1, h2, h3⟩, h4⟩
  have e2 : ∀ m, (Tn m).filter (fun t => (Av t ∧ t ≠ leaf) ∧ RI t) =
      (Tn m).filter (fun t => Av t ∧ RI t) := fun m =>
    Finset.filter_congr (fun t _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, RI_ne t h.2⟩, h.2⟩⟩)
  have h := card_bad n Av (fun t => Av t ∧ t ≠ leaf) LI RI
  simp only [e2] at h
  simp only [cN, cA, cB, cF]
  rw [e]
  exact h

/-- The g.f. of the avoiding trees. -/
noncomputable def SF : ℚ⟦X⟧ := PowerSeries.mk (fun n => (cF n : ℚ))
/-- The g.f. of the avoiding trees that are nodes. -/
noncomputable def SN : ℚ⟦X⟧ := PowerSeries.mk (fun n => (cN n : ℚ))
/-- The g.f. of the avoiding trees whose left child is a node. -/
noncomputable def SA : ℚ⟦X⟧ := PowerSeries.mk (fun n => (cA n : ℚ))
/-- The g.f. of the avoiding trees whose right child is a node. -/
noncomputable def SB : ℚ⟦X⟧ := PowerSeries.mk (fun n => (cB n : ℚ))

lemma coeff_prod (f g : ℕ → ℕ) (n : ℕ) :
    coeff n (PowerSeries.mk (fun n => (f n : ℚ)) * PowerSeries.mk (fun n => (g n : ℚ))) =
      ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, f ij.1 * g ij.2 : ℕ) : ℚ) := by
  rw [coeff_mul]
  push_cast
  simp only [coeff_mk]

lemma SF_eq : SF = X + SN := by
  ext n
  rw [SF, SN, map_add, coeff_mk, coeff_mk, coeff_X, cF_eq]
  push_cast
  split_ifs <;> simp

lemma SN_eq : SN + SA * SB = SF * SF := by
  ext n
  rw [map_add, SN, SA, SB, SF, coeff_mk, coeff_prod, coeff_prod, ← Nat.cast_add, cN_eq]

lemma SA_eq : SA + SA * SB = SN * SF := by
  ext n
  rw [map_add, SN, SA, SB, SF, coeff_mk, coeff_prod, coeff_prod, ← Nat.cast_add, cA_eq]

lemma SB_eq : SB + SA * SB = SF * SN := by
  ext n
  rw [map_add, SN, SA, SB, SF, coeff_mk, coeff_prod, coeff_prod, ← Nat.cast_add, cB_eq]

lemma SF_quad : (X - 2) * X * SF ^ 2 + (2 * X ^ 2 - 2 * X + 1) * SF + (X - 1) * X = 0 := by
  have e1 : SA = SB := by linear_combination SA_eq - SB_eq
  have e2 : SA = SF - X - X * SF := by linear_combination SA_eq - SN_eq - (1 + SF) * SF_eq
  linear_combination SN_eq + SF_eq - (SA + SF - X - X * SF) * e2 + SA * e1

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

lemma cF_zero : cF 0 = 0 := by
  classical
  rw [cF, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  rw [mem_Tn] at ht
  have := leaves_pos t
  omega

lemma SF_const : constantCoeff SF = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, SF, coeff_mk, cF_zero, Nat.cast_zero]

lemma S_eq_T : S = 2 * (X - 2) * X * SF + 2 * X ^ 2 - 2 * X + 1 := by
  have hT : (2 * (X - 2) * X * SF + 2 * X ^ 2 - 2 * X + 1) ^ 2 = R := by
    rw [R]
    linear_combination 4 * (X - 2) * X * SF_quad
  have hz : (S - (2 * (X - 2) * X * SF + 2 * X ^ 2 - 2 * X + 1)) *
      (S + (2 * (X - 2) * X * SF + 2 * X ^ 2 - 2 * X + 1)) = 0 := by
    linear_combination S_sq - hT
  rcases mul_eq_zero.1 hz with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have := congrArg constantCoeff h
    simp [S_const, SF_const] at this

lemma gf_eq (n : ℕ) : gf n = coeff n SF := by
  have hC : (8 - 8 * X + 2 * X ^ 2 : ℚ⟦X⟧) * (8 - 8 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [map_ofNat])
  have hG : (2 * X - 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4 + (-2 * X + X ^ 2) * S) *
      (8 - 8 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ = X * (X * SF) := by
    have h1 : 2 * X - 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4 + (-2 * X + X ^ 2) * S =
        X * (X * SF) * (8 - 8 * X + 2 * X ^ 2) := by
      rw [S_eq_T]
      ring
    rw [h1, mul_assoc, hC, mul_one]
  rw [gf, hG, coeff_succ_X_mul, coeff_succ_X_mul]

open Classical in
lemma a_eq (n : ℕ) : a n = cF n := by
  have hs : ∀ t : BTree, (t.leaves = n ∧ ¬ Contains pat t) ↔ t ∈ (Tn n).filter Av := by
    intro t
    rw [Finset.mem_filter, mem_Tn, avoid_iff]
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight hs), Nat.card_eq_fintype_card, Fintype.card_coe,
    cF]

-- The former edition's proof by @ivillar, for gf (its statement, its proof).
noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem par_rec : ∀ n : ℕ, 5 ≤ n →
    (2 * (n : ℚ) + 2) * gf n + (-9 * (n : ℚ) + 3) * gf (n - 1) + (4 * (n : ℚ) - 2) * gf (n - 2)
      + (8 * (n : ℚ) - 28) * gf (n - 3) + (-4 * (n : ℚ) + 14) * gf (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold gf
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      C 8 * D A * X - C 36 * D A * X ^ 2 + C 16 * D A * X ^ 3 + C 32 * D A * X ^ 4
        - C 16 * D A * X ^ 5 - C 8 * A + C 48 * A * X - C 8 * A * X ^ 2 - C 80 * A * X ^ 3
        + C 24 * A * X ^ 4 =
      C 16 * X ^ 3 - C 36 * X ^ 4 + C 8 * X ^ 5 + C 8 * X ^ 6 := by
    refine mul_left_cancel₀ (a := (4 - 4 * X + X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (-2 * X + X ^ 2)
      (A * (8 - 8 * X + 2 * X ^ 2) - (2 * X - 5 * X ^ 2 + 6 * X ^ 3 - 2 * X ^ 4))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination (-1) * h
  have c := congrArg (coeff (k + 7)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

theorem core_result :
    (∀ n : ℕ, (a n : ℚ) = gf n) ∧
    (∀ n : ℕ, 5 ≤ n →
    (2 * (n : ℚ) + 2) * (a n : ℚ) + (-9 * (n : ℚ) + 3) * (a (n - 1) : ℚ) + (4 * (n : ℚ) - 2) * (a (n - 2) : ℚ)
      + (8 * (n : ℚ) - 28) * (a (n - 3) : ℚ) + (-4 * (n : ℚ) + 14) * (a (n - 4) : ℚ) = 0) := by
  have hc : ∀ n : ℕ, (a n : ℚ) = gf n := fun n => by
    rw [a_eq, gf_eq, SF, coeff_mk]
  refine ⟨hc, fun n hn => ?_⟩
  simp only [hc]
  exact par_rec n hn

end OMA.P_oeis_a159769_c2

open OMA.S_oeis_a159769_c2 OMA.P_oeis_a159769_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a159769_c2.main := core_result
