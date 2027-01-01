import OMAStatements.S_oeis_a055392_c2
import Mathlib

/-!
Route. Parts (i) and (iii) are this edition's. A bracketing of m+1 zeros is a binary tree with m
internal nodes (Mathlib's `BinaryTree.treesOfNumNodesEq m`). Let Z m and O m count those trees of
value 0 and 1, and let β, ζ, ω be their generating series; β is the Catalan series. Splitting at
the root, a tree has value 1 exactly when both subtrees have value 0, so ω = X ζ^2, while
ζ + ω = β = 1 + X β^2. Then T' = 1 - 2Xβ has T'^2 = 1 - 4X, and W' = 1 + 2Xζ has
W'^2 = 3 - 2T'. Square roots with constant term 1 are unique in ℚ⟦X⟧, so any T, W, G as in the
hypotheses are T', W' and 1 + Xζ, and the coefficient of x^(m+1) in G is Z m = a (m+1). Part (iii)
applies (ii) to these series.

Part (ii) is the earlier edition's proof on upstream main (proofs/oeis-a055392.lean), copied
unchanged as the lemma `parent_part`. Credit: @ivillar for the earlier statement, and the
authors of that proof.
-/

namespace OMA.P_oeis_a055392_c2

open PowerSeries Finset OMA.S_oeis_a055392_c2

/-! The earlier edition's proof, copied. -/

theorem parent_part : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X →
      coeff 0 T = 1 →
      W ^ 2 = 3 - 2 * T →
      coeff 0 W = 1 →
      G * 2 = 1 + W →
      coeff 0 G = 1 →
      ∀ n : ℕ, 6 ≤ n →
        (-500 * (n : ℚ) + 500 * (n : ℚ) ^ 2) * coeff n G + (1200 - 1700 * (n : ℚ) + 500 * (n : ℚ) ^ 2) * coeff (n - 1) G +
          (16920 - 9260 * (n : ℚ) + 500 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-1637508 + 966559 * (n : ℚ) - 140161 * (n : ℚ) ^ 2) * coeff (n - 3) G +
          (210168 - 53018 * (n : ℚ) + 500 * (n : ℚ) ^ 2) * coeff (n - 4) G + (39116364 - 15685760 * (n : ℚ) + 1568576 * (n : ℚ) ^ 2) * coeff (n - 5) G = 0 := by
  intro T W G h1 _ h2 _ h3 _ n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have t1 := congrArg (d⁄dX ℚ) h3
  simp [← map_ofNat C] at t1
  simp only [map_ofNat] at t1
  have t2 := congrArg (d⁄dX ℚ) h2
  have t3 := congrArg (d⁄dX ℚ) h1
  simp [← map_ofNat C] at t2 t3
  simp only [map_ofNat] at t2 t3
  have e3 : (2 - 8 * X) * d⁄dX ℚ T = -4 * T := by
    linear_combination T * t3 - 2 * d⁄dX ℚ T * h1
  have e4 : (10 - 8 * X - 128 * X ^ 2) * d⁄dX ℚ W = (8 - 32 * X) * W + 12 * T * W := by
    linear_combination ((3 - 12 * X) * W + (2 - 8 * X) * T * W) * t2 - (3 * W + 2 * T * W) * e3
      + ((-6 + 24 * X) * d⁄dX ℚ W + (-4 + 16 * X) * T * d⁄dX ℚ W) * h2 + (8 * W + (8
      - 32 * X) * d⁄dX ℚ W) * h1
  have e5 : (20 - 16 * X - 256 * X ^ 2) * d⁄dX ℚ G = (8 - 32 * X) * W + 12 * T * W := by
    linear_combination (10 - 8 * X - 128 * X ^ 2) * t1 + e4
  have t4 := congrArg (d⁄dX ℚ) e5
  simp [← map_ofNat C] at t4
  simp only [map_ofNat] at t4
  -- Use the Euler operator G ↦ (X G)′ to keep coefficient extraction diagonal.
  have key :
      4000 * G - 6000 * d⁄dX ℚ (X * G) + 2000 * d⁄dX ℚ (X * d⁄dX ℚ (X * G)) + 4800 * (X * G)
        - 6800 * (X * d⁄dX ℚ (X * G)) + 2000 * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))
        + 32640 * (X * (X * G)) - 33040 * (X * (X * d⁄dX ℚ (X * G)))
        + 2000 * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 1060136 * (X * (X * (X * G)))
        + 1623660 * (X * (X * (X * d⁄dX ℚ (X * G))))
        - 560644 * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))
        + 222456 * (X * (X * (X * (X * G)))) - 200072 * (X * (X * (X * (X * d⁄dX ℚ (X * G)))))
        + 2000 * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))
        + 5882160 * (X * (X * (X * (X * (X * G)))))
        - 12548608 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * G))))))
        + 6274304 * (X * (X * (X * (X * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) =
      800 * X ^ 2 + 1440 * X ^ 3 + 12192 * X ^ 4 - 196072 * X ^ 5 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    refine mul_left_cancel₀ (a := (-5 + 4 * X + 64 * X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    linear_combination (-500 * X ^ 2 - 500 * X ^ 3 - 500 * X ^ 4 + 140161 * X ^ 5 - 500 * X ^ 6
      - 1568576 * X ^ 7) * t4 + (-200 * X ^ 2 - 6760 * X ^ 3 - 14568 * X ^ 4 - 48518 * X ^ 5
      + 1568576 * X ^ 6) * e5 + (-400 * X ^ 2 + 880 * X ^ 3 - 3216 * X ^ 4 + 122420 * X ^ 5
      - 392144 * X ^ 6 + (-600 * X ^ 2 - 1080 * X ^ 3 - 9144 * X ^ 4
      + 147054 * X ^ 5) * T) * e4 + (-3000 * X ^ 2 - 15000 * X ^ 3 - 63000 * X ^ 4
      + 588966 * X ^ 5 + 2352864 * X ^ 6) * W * e3 + (-4000 * X ^ 2 - 4000 * X ^ 3
      - 4000 * X ^ 4 + 1121288 * X ^ 5 - 4000 * X ^ 6 - 12548608 * X ^ 7) * h3 + (-7200 * X ^ 2
      - 12960 * X ^ 3 - 109728 * X ^ 4 + 1764648 * X ^ 5) * W * h1
  have := congrArg (coeff (m + 6)) key
  simp [← map_ofNat C, coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination (1 / 4 : ℚ) * this

/-! Bracketings as binary trees. -/

def toBr : BinaryTree Unit → Bracketing
  | .nil => .zero
  | .node _ l r => .op (toBr l) (toBr r)

def ofBr : Bracketing → BinaryTree Unit
  | .zero => .nil
  | .op l r => .node () (ofBr l) (ofBr r)

lemma toBr_ofBr (b : Bracketing) : toBr (ofBr b) = b := by
  induction b with
  | zero => rfl
  | op l r ihl ihr => simp [ofBr, toBr, ihl, ihr]

lemma toBr_injective : Function.Injective toBr := by
  intro s t h
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | node _ _ _ => simp [toBr] at h
  | node u l r ihl ihr => cases t with
    | nil => simp [toBr] at h
    | node v l' r' =>
      simp only [toBr, Bracketing.op.injEq] at h
      rw [ihl h.1, ihr h.2]

lemma zeros_toBr (t : BinaryTree Unit) : zeros (toBr t) = t.numNodes + 1 := by
  induction t with
  | nil => rfl
  | node _ l r ihl ihr => simp [toBr, zeros, ihl, ihr, BinaryTree.numNodes]; ring

/-- The trees with m internal nodes and value 0. -/
def Zs (m : ℕ) : Finset (BinaryTree Unit) :=
  (BinaryTree.treesOfNumNodesEq m).filter fun t => value (toBr t) = 0

lemma a_succ (m : ℕ) : a (m + 1) = #(Zs m) := by
  have : {b : Bracketing | zeros b = m + 1 ∧ value b = 0} = toBr '' (Zs m : Set (BinaryTree Unit)) := by
    ext b
    simp only [Set.mem_image, Zs, coe_filter, BinaryTree.mem_treesOfNumNodesEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨ofBr b, ⟨?_, ?_⟩, toBr_ofBr b⟩
      · have := zeros_toBr (ofBr b); rw [toBr_ofBr] at this; omega
      · rw [toBr_ofBr]; exact h2
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨by rw [zeros_toBr, h1], h2⟩
  rw [a, this, Set.ncard_image_of_injective _ toBr_injective, Set.ncard_coe_finset]

lemma value_node (l r : BinaryTree Unit) :
    value (toBr (BinaryTree.node () l r)) = hash (value (toBr l)) (value (toBr r)) := rfl

lemma disj (m : ℕ) : (Set.PairwiseDisjoint (↑(antidiagonal m)) fun ij : ℕ × ℕ =>
    BinaryTree.pairwiseNode (BinaryTree.treesOfNumNodesEq ij.1) (BinaryTree.treesOfNumNodesEq ij.2)) := by
  simp_rw [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left]
  aesop

lemma card_ones (m : ℕ) :
    #((BinaryTree.treesOfNumNodesEq (m + 1)).filter fun t => ¬ value (toBr t) = 0) =
      ∑ ij ∈ antidiagonal m, #(Zs ij.1) * #(Zs ij.2) := by
  rw [BinaryTree.treesOfNumNodesEq_succ, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    rw [filter_map, card_map, ← card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, Function.comp, Zs]
    change (_ ∧ _) ∧ ¬ value (toBr (BinaryTree.node () x y)) = 0 ↔ _
    rw [value_node]; unfold OMA.S_oeis_a055392_c2.hash
    split_ifs with h <;> simp [h]
    intro _ hx _ hy; exact h ⟨hx, hy⟩
  · intro i hi j hj hij
    exact disjoint_filter_filter (disj m hi hj hij)

lemma card_split (m : ℕ) :
    #(Zs m) + #((BinaryTree.treesOfNumNodesEq m).filter fun t => ¬ value (toBr t) = 0) = catalan m := by
  rw [Zs, card_filter_add_card_filter_not, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

lemma sq_unique {S S' : ℚ⟦X⟧} (h : S ^ 2 = S' ^ 2) (h1 : constantCoeff S = 1)
    (h2 : constantCoeff S' = 1) : S = S' := by
  have hne : S + S' ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    rw [map_add, h1, h2, map_zero] at this
    norm_num at this
  have : (S - S') * (S + S') = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 hne

/-- The generating series. -/
noncomputable def ζ : ℚ⟦X⟧ := mk fun m => (#(Zs m) : ℚ)
noncomputable def ω : ℚ⟦X⟧ :=
  mk fun m => (#((BinaryTree.treesOfNumNodesEq m).filter fun t => ¬ value (toBr t) = 0) : ℚ)
noncomputable def β : ℚ⟦X⟧ := mk fun m => (catalan m : ℚ)

lemma hβ : β = 1 + X * β ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [β]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add, pow_two, coeff_mul]
    simp only [β, coeff_mk]
    rw [catalan_succ']
    push_cast
    rfl

lemma hω : ω = X * ζ ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [ω, value, toBr]
  · rw [coeff_succ_X_mul, pow_two, coeff_mul]
    simp only [ω, ζ, coeff_mk]
    rw [card_ones]
    push_cast
    rfl

lemma hsum : ζ + ω = β := by
  ext n
  simp only [map_add, ζ, ω, β, coeff_mk]
  rw [← card_split n]
  push_cast
  rfl

lemma hT : (1 - 2 * X * β) ^ 2 = 1 - 4 * X := by
  linear_combination (-4 * X) * hβ

lemma hW : (1 + 2 * X * ζ) ^ 2 = 3 - 2 * (1 - 2 * X * β) := by
  linear_combination (4 * X) * hsum - (4 * X) * hω

lemma pin (T W G : ℚ⟦X⟧) (h1 : T ^ 2 = 1 - 4 * X) (h1' : coeff 0 T = 1)
    (h2 : W ^ 2 = 3 - 2 * T) (h2' : coeff 0 W = 1) (h3 : G * 2 = 1 + W) :
    G = 1 + X * ζ := by
  have eT : T = 1 - 2 * X * β := by
    refine sq_unique (h1.trans hT.symm) ?_ ?_
    · rw [← coeff_zero_eq_constantCoeff_apply]; exact h1'
    · simp
  have eW : W = 1 + 2 * X * ζ := by
    refine sq_unique (by rw [h2, hW, eT]) ?_ ?_
    · rw [← coeff_zero_eq_constantCoeff_apply]; exact h2'
    · simp
  have h2ne : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    rw [map_ofNat, map_zero] at this
    norm_num at this
  refine mul_right_cancel₀ h2ne ?_
  rw [h3, eW]
  ring

theorem part_one : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X →
      coeff 0 T = 1 →
      W ^ 2 = 3 - 2 * T →
      coeff 0 W = 1 →
      G * 2 = 1 + W →
      coeff 0 G = 1 →
      ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = coeff n G := by
  intro T W G h1 h1' h2 h2' h3 _ n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pin T W G h1 h1' h2 h2' h3, map_add, coeff_one, if_neg (by omega), zero_add,
    coeff_succ_X_mul, a_succ]
  simp [ζ]

theorem part_three : ∀ n : ℕ, 6 ≤ n →
      (-500 * (n : ℚ) + 500 * (n : ℚ) ^ 2) * a n + (1200 - 1700 * (n : ℚ) + 500 * (n : ℚ) ^ 2) * a (n - 1) +
        (16920 - 9260 * (n : ℚ) + 500 * (n : ℚ) ^ 2) * a (n - 2) + (-1637508 + 966559 * (n : ℚ) - 140161 * (n : ℚ) ^ 2) * a (n - 3) +
        (210168 - 53018 * (n : ℚ) + 500 * (n : ℚ) ^ 2) * a (n - 4) + (39116364 - 15685760 * (n : ℚ) + 1568576 * (n : ℚ) ^ 2) * a (n - 5) = 0 := by
  intro n hn
  have hT0 : coeff 0 (1 - 2 * X * β) = 1 := by simp
  have hW0 : coeff 0 (1 + 2 * X * ζ) = 1 := by simp
  have hG : (1 + X * ζ) * 2 = 1 + (1 + 2 * X * ζ) := by ring
  have hG0 : coeff 0 (1 + X * ζ) = 1 := by simp
  have key := parent_part _ _ _ hT hT0 hW hW0 hG hG0 n hn
  have e := part_one _ _ _ hT hT0 hW hW0 hG hG0
  rw [e n (by omega), e (n - 1) (by omega), e (n - 2) (by omega), e (n - 3) (by omega),
    e (n - 4) (by omega), e (n - 5) (by omega)]
  exact key

end OMA.P_oeis_a055392_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a055392_c2.main :=
  ⟨OMA.P_oeis_a055392_c2.part_one, OMA.P_oeis_a055392_c2.parent_part,
    OMA.P_oeis_a055392_c2.part_three⟩
