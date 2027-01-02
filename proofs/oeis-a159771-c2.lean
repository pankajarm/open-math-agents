import OMAStatements.S_oeis_a159771_c2
import Mathlib

/-
Route. Mathar's recurrence is the parent's proof (first proof by pattie7703, pull request 19701, as
shortened by PrimordialAA, Lede-dev and Ixionnyu; the merged version), copied into the namespace
Parent below; the lemma S_sq repeats its first lines. The count: the pattern sits at the root of
node a b exactly when Qp b holds (the left child of b has two children and Rp holds for the right
child of b, Rp t meaning that the left child of t has two children). Splitting the trees with m + 1
vertices with two children by their two subtrees (Mathlib's treesOfNumNodesEq) gives, for the series
FA, FR, FQ of the avoiding trees, the avoiding trees with Rp and those with Qp, counted by vertices
with two children: FA = 1 + X FA (FA - FQ), FR = X (FA - 1)(FA - FQ), FQ = X (FA - 1)(FR - FQ).
Eliminating FR and FQ, T = 1 - 2X + 3X^2 - 4X^2 FA satisfies T^2 = R; T and S both have constant
term 1, so T = S, and a n is the coefficient of x^(n - 1) in FA.
-/


namespace OMA.P_oeis_a159771_c2.Parent
open PowerSeries OMA.S_oeis_a159771_c2

private theorem parent_rec : ∀ n : ℕ, 5 ≤ n →
    ((n : ℚ) + 1) * a n + (-4 * (n : ℚ) + 2) * a (n - 1) + (2 * (n : ℚ) - 4) * a (n - 2)
      + (-4 * (n : ℚ) + 14) * a (n - 3) + ((n : ℚ) - 5) * a (n - 4) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, sq, ← binomialSeries_add,
      show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
    simp [← coe_substAlgHom u, substAlgHom_X]
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have g := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  have elimRoot {B P : ℚ⟦X⟧} (eq : B = P - S) :
      2*R*d⁄dX ℚ (P-B) = d⁄dX ℚ R*(P-B) := by
    rw [eq, ← s]
    simp
    ring
  have h := elimRoot g
  simp [R, ← map_ofNat C] at h
  simp only [map_ofNat] at h
  have q : d⁄dX ℚ A*(-8+32*X-16*X^2+32*X^3-8*X^4) +
      A*(-16+16*X-48*X^2+16*X^3) = -16*X+24*X^2+8*X^4 := by
    linear_combination h
  have c := congrArg (coeff (k+5)) q
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat C] at c ⊢
  linarith

end OMA.P_oeis_a159771_c2.Parent

namespace OMA.P_oeis_a159771_c2
open PowerSeries Finset BinaryTree OMA.S_oeis_a159771_c2

def Rp : BinaryTree Unit → Prop
  | .nil => False
  | .node _ a _ => a ≠ .nil

def Qp : BinaryTree Unit → Prop
  | .nil => False
  | .node _ a b => a ≠ .nil ∧ Rp b

def Av (T : BinaryTree Unit) : Prop := ¬ Contains pattern T

lemma matches_cherry (t : BinaryTree Unit) :
    Matches (.node () .nil .nil) t ↔ t ≠ .nil := by
  cases t with
  | nil => simp [Matches]
  | node u s t => simp [Matches]

lemma matches_p2 (t : BinaryTree Unit) :
    Matches (.node () (.node () .nil .nil) .nil) t ↔ Rp t := by
  cases t with
  | nil => simp [Matches, Rp]
  | node u s t => simp [Matches, Rp, matches_cherry]

lemma matches_pat (u : Unit) (a b : BinaryTree Unit) :
    Matches pattern (.node u a b) ↔ Qp b := by
  cases b with
  | nil => simp [pattern, Matches, Qp]
  | node v s t => simp [pattern, Matches, Qp, matches_cherry, matches_p2]

lemma av_nil : Av .nil := by
  simp [Av, Contains, pattern, Matches]

lemma av_node (u : Unit) (a b : BinaryTree Unit) :
    Av (.node u a b) ↔ Av a ∧ (Av b ∧ ¬ Qp b) := by
  simp only [Av, Contains, matches_pat]
  tauto

lemma Q_R {T : BinaryTree Unit} (h : Qp T) : Rp T := by
  cases T with
  | nil => exact h.elim
  | node u a b =>
    cases b with
    | nil => exact h.2.elim
    | node v s t => exact h.1

open Classical in
lemma card_node_filter (Ψ φ₁ φ₂ : BinaryTree Unit → Prop)
    (h : ∀ a b, Ψ (.node () a b) ↔ φ₁ a ∧ φ₂ b) (m : ℕ) :
    ((treesOfNumNodesEq (m + 1)).filter Ψ).card =
      ∑ ij ∈ antidiagonal m, ((treesOfNumNodesEq ij.1).filter φ₁).card *
        ((treesOfNumNodesEq ij.2).filter φ₂).card := by
  rw [treesOfNumNodesEq_succ, filter_biUnion, card_biUnion]
  · apply sum_congr rfl
    rintro ⟨i, j⟩ _
    rw [pairwiseNode, filter_map, card_map, ← card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_treesOfNumNodesEq]
    change (_ ∧ Ψ (node () x y)) ↔ _
    rw [h]
    tauto
  · intro p _ q _ hpq
    simp only [Function.onFun]
    apply Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    simp_rw [disjoint_left]
    intro t ht1 ht2
    simp only [pairwiseNode, mem_map, mem_product, mem_treesOfNumNodesEq] at ht1 ht2
    obtain ⟨⟨x1, y1⟩, ⟨hx1, hy1⟩, rfl⟩ := ht1
    obtain ⟨⟨x2, y2⟩, ⟨hx2, hy2⟩, he⟩ := ht2
    have he' : node () x2 y2 = node () x1 y1 := he
    injection he' with _ e1 e2
    subst e1 e2
    apply hpq
    have hp := mem_antidiagonal.mp ‹p ∈ antidiagonal m›
    have hq := mem_antidiagonal.mp ‹q ∈ antidiagonal m›
    ext <;> simp_all <;> omega


open Classical

noncomputable def cnt (φ : BinaryTree Unit → Prop) (m : ℕ) : ℕ :=
  ((treesOfNumNodesEq m).filter φ).card

noncomputable def ser (φ : BinaryTree Unit → Prop) : PowerSeries ℚ := mk (fun m => (cnt φ m : ℚ))

lemma ser_node (Ψ φ₁ φ₂ : BinaryTree Unit → Prop) (h : ∀ a b, Ψ (.node () a b) ↔ φ₁ a ∧ φ₂ b) :
    ser Ψ = C ((cnt Ψ 0 : ℕ) : ℚ) + X * (ser φ₁ * ser φ₂) := by
  ext n
  rcases n with _ | m
  · simp [ser]
  · rw [map_add, coeff_C, if_neg (by omega), coeff_succ_X_mul, coeff_mul, zero_add]
    simp only [ser, coeff_mk]
    unfold cnt
    rw [card_node_filter Ψ φ₁ φ₂ h m]
    push_cast
    rfl

lemma cnt_split (φ ψ : BinaryTree Unit → Prop) (m : ℕ) :
    cnt φ m = cnt (fun T => φ T ∧ ¬ ψ T) m + cnt (fun T => φ T ∧ ψ T) m := by
  unfold cnt
  have := card_filter_add_card_filter_not (s := (treesOfNumNodesEq m).filter φ) (p := ψ)
  rw [filter_filter, filter_filter] at this
  rw [add_comm]
  convert this.symm

lemma cnt_congr {φ ψ : BinaryTree Unit → Prop} (h : ∀ T, φ T ↔ ψ T) (m : ℕ) : cnt φ m = cnt ψ m := by
  have : φ = ψ := funext fun T => propext (h T)
  rw [this]

lemma cnt_zero (φ : BinaryTree Unit → Prop) : cnt φ 0 = if φ .nil then 1 else 0 := by
  unfold cnt
  rw [treesOfNumNodesEq_zero]
  by_cases hφ : φ .nil
  · rw [if_pos hφ, filter_singleton, if_pos hφ, card_singleton]
  · rw [if_neg hφ, filter_singleton, if_neg hφ, card_empty]

lemma cnt_eq_zero (φ : BinaryTree Unit → Prop) (m : ℕ)
    (h : ∀ T : BinaryTree Unit, T.numNodes = m → ¬ φ T) : cnt φ m = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro T hT
  exact h T (mem_treesOfNumNodesEq.mp hT)

lemma cnt_ne_nil (m : ℕ) : cnt (fun T => Av T ∧ T ≠ .nil) m + (if m = 0 then 1 else 0) = cnt Av m := by
  rcases m with _ | m
  · rw [cnt_zero, cnt_zero, if_pos av_nil, if_neg (by simp)]; rfl
  · rw [if_neg (by omega), add_zero, cnt_split Av (fun T => T = .nil) (m + 1)]
    have : cnt (fun T => Av T ∧ T = .nil) (m + 1) = 0 := by
      apply cnt_eq_zero
      intro T hT h
      rw [h.2] at hT
      simp at hT
    rw [this, add_zero]

noncomputable def FA : PowerSeries ℚ := ser Av
noncomputable def FQ : PowerSeries ℚ := ser (fun T => Av T ∧ Qp T)
noncomputable def FR : PowerSeries ℚ := ser (fun T => Av T ∧ Rp T)

lemma ser_sub (φ ψ : BinaryTree Unit → Prop) :
    ser (fun T => φ T ∧ ¬ ψ T) = ser φ - ser (fun T => φ T ∧ ψ T) := by
  ext n
  simp only [ser, coeff_mk, map_sub]
  rw [cnt_split φ ψ n]
  push_cast
  ring

lemma ser_ne_nil : ser (fun T => Av T ∧ T ≠ .nil) = FA - 1 := by
  ext n
  simp only [FA, ser, coeff_mk, map_sub, coeff_one]
  rw [← cnt_ne_nil n]
  split_ifs <;> push_cast <;> ring

lemma hA : FA = 1 + X * (FA * (FA - FQ)) := by
  have h := ser_node Av Av (fun T => Av T ∧ ¬ Qp T) (fun a b => av_node () a b)
  rw [ser_sub, cnt_zero, if_pos av_nil] at h
  simpa [FA, FQ] using h

lemma hR : FR = X * ((FA - 1) * (FA - FQ)) := by
  have h := ser_node (fun T => Av T ∧ Rp T) (fun T => Av T ∧ T ≠ .nil)
    (fun T => Av T ∧ ¬ Qp T) (fun a b => by simp only [av_node, Rp]; tauto)
  rw [ser_ne_nil, ser_sub, cnt_zero, if_neg (by simp [Rp])] at h
  simpa [FA, FQ, FR] using h

lemma hQ : FQ = X * ((FA - 1) * (FR - FQ)) := by
  have h := ser_node (fun T => Av T ∧ Qp T) (fun T => Av T ∧ T ≠ .nil)
    (fun T => (Av T ∧ Rp T) ∧ ¬ Qp T) (fun a b => by
      simp only [av_node, Qp]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
        exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
      · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3⟩
        exact ⟨⟨h1, h2, h3⟩, h4, h5⟩)
  rw [ser_ne_nil, ser_sub, cnt_zero, if_neg (by simp [Qp])] at h
  have e : (fun T => (Av T ∧ Rp T) ∧ Qp T) = (fun T => Av T ∧ Qp T) :=
    funext fun T => propext ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Q_R h.2⟩, h.2⟩⟩
  rw [e] at h
  simpa [FA, FQ, FR] using h


lemma T_sq : (1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 2 * FA : PowerSeries ℚ) ^ 2 = R := by
  have h1 := hA
  have h2 := hR
  have h3 := hQ
  unfold R
  linear_combination (8 * X) * ((X * FA) * X) * h3 + (8 * X) * ((X * FA - X) * (X * FA) * X) * h2
    - (8 * X) * (((X * FA - X) ^ 2 + (X * FA - X) + 1) * X) * h1

/-- From the parent's proof (its first lines). -/
lemma S_sq : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← subst_pow u, sq, ← binomialSeries_add,
    show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat]
  simp [← coe_substAlgHom u, substAlgHom_X]

lemma S_const : constantCoeff S = 1 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have h1 : S = (1 : PowerSeries ℚ).subst (R - 1) +
      (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) := by
    rw [S, ← subst_add u]
    congr 1
    ring
  have h2 : (1 : PowerSeries ℚ).subst (R - 1) = 1 := by
    rw [← coe_substAlgHom u]
    exact map_one _
  have hR0 : constantCoeff (R - 1) = 0 := by simp [R]
  have h3 := constantCoeff_subst_eq_zero (a := R - 1) hR0
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  rw [h1, map_add, h2]
  simp only [map_one]
  have h3' : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1)) = 0 :=
    h3
  rw [h3', add_zero]

lemma T_eq : (1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 2 * FA : PowerSeries ℚ) = S := by
  have h : ((1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 2 * FA) - S) *
      ((1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 2 * FA) + S) = 0 := by
    linear_combination T_sq - S_sq
  have hne : ((1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 2 * FA) + S : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    rw [map_add, S_const] at this
    simp at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = (cnt Av (n - 1) : ℚ) := by
  unfold a
  rw [← T_eq]
  have h4 : (4 : PowerSeries ℚ) * 4⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    rw [show (4 : PowerSeries ℚ) = C 4 from (map_ofNat C 4).symm, constantCoeff_C]; norm_num)
  have e : (1 - 2 * X + 3 * X ^ 2 - (1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 2 * FA)) *
      (4 : PowerSeries ℚ)⁻¹ = X ^ 2 * FA := by
    calc _ = X ^ 2 * FA * ((4 : PowerSeries ℚ) * 4⁻¹) := by ring
      _ = X ^ 2 * FA := by rw [h4, mul_one]
  rw [e, show n + 1 = (n - 1) + 2 by omega, coeff_X_pow_mul]
  simp [FA, ser]

lemma avoiders_eq (n : ℕ) (hn : 1 ≤ n) : avoiders n = cnt Av (n - 1) := by
  unfold avoiders cnt
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro T
  rw [mem_filter, mem_treesOfNumNodesEq, numLeaves_eq_numNodes_succ]
  unfold Av
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma count_eq (n : ℕ) (hn : 1 ≤ n) : (avoiders n : ℚ) = a n := by
  rw [avoiders_eq n hn, a_eq n hn]

end OMA.P_oeis_a159771_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a159771_c2.main :=
  ⟨OMA.P_oeis_a159771_c2.Parent.parent_rec, OMA.P_oeis_a159771_c2.count_eq⟩
