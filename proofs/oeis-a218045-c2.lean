import OMAStatements.S_oeis_a218045_c2
import Mathlib

/-!
Proof of the edition oeis-a218045-c2.

The second conjunct is the parent's theorem (Mathar's recurrence, corrected to n >= 5). Its proof is the
one on the upstream default branch, filed by @Cameron-Lyons (site receipt 172030, landed in commit
d84bfe5510; the parent statement is by @ivillar, pull request 19179), copied below with credit. Adapted
only: it sits in a namespace, its final theorem is renamed `ParentA218045.parent_thm` with the
parent's main written out, and its heartbeat option line is dropped (it checks without it).

The first conjunct is the edition's own (@pankajarm). Yildiz (arXiv:1205.5595, Propositions 4.2 and
4.3) gives the same count on paper.
* `decomp`: a pair (node l r, v) with n + 2 leaves splits, by the number of leaves of l, into pairs
  (l, first values) and (r, remaining values); this gives the Catalan-style convolutions for all rows
  (g), false rows (f) and case 3 rows: g = 2x + g^2, f = x + (g - f) f, and the case 3 series is f^2.
* `count_G`: T = 1 - 2g and W = 4f + 1 + T are the square roots with the given constant terms (a square
  root in Q[[x]] with nonzero constant term is unique), and then G = f^2.
-/
namespace ParentA218045
open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

theorem parent_thm : ∀ T W G : ℚ⟦X⟧, T ^ 2 = 1 - 8 * X →
    coeff 0 T = 1 →
    W ^ 2 = 2 + 2 * T + 8 * X →
    coeff 0 W = 2 →
    8 * G = 2 + 2 * T - (1 + T) * W →
    ∀ n : ℕ, 5 ≤ n →
      (3 * (n : ℚ) - 5 * (n : ℚ) ^ 2 + 2 * (n : ℚ) ^ 3) * coeff n G + (70 - 148 * (n : ℚ) + 100 * (n : ℚ) ^ 2 - 22 * (n : ℚ) ^ 3) * coeff (n - 1) G +
        (1400 - 1272 * (n : ℚ) + 336 * (n : ℚ) ^ 2 - 24 * (n : ℚ) ^ 3) * coeff (n - 2) G + (-25760 + 21024 * (n : ℚ) - 5696 * (n : ℚ) ^ 2 + 512 * (n : ℚ) ^ 3) * coeff (n - 3) G +
        (-40320 + 28544 * (n : ℚ) - 6656 * (n : ℚ) ^ 2 + 512 * (n : ℚ) ^ 3) * coeff (n - 4) G = 0 := by
  intro T W G hT _ hW hW0 hG n hn
  -- Use a first-order linear system for T, W and their product.
  obtain ⟨V,hv⟩ : ∃ V, V = T*W := ⟨_,rfl⟩
  have dt := congrArg (derivative ℚ) hT
  have dw := congrArg (derivative ℚ) hW
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dt dw
  have b : 8*G - 2 - 2*T + W + V = 0 := by rw [hv]; linear_combination hG
  have a : 2*(1-8*X)*derivative ℚ T + 8*T = 0 := by
    linear_combination T*dt - 2*derivative ℚ T*hT
  have c : (1-8*X)*(4*X*(1+X))*derivative ℚ W - (1+2*X)*(1-8*X)*W - (2*X-1)*V = 0 := by
    have nz : W ≠ 0 := by intro h; simp [h] at hW0
    rw [hv]
    apply mul_left_cancel₀ nz
    linear_combination (1-8*X)*(2*X*(1+X))*dw + (2*X*(1+X))*a -
      ((1+2*X)*(1-8*X)+(2*X-1)*T)*hW - 2*(2*X-1)*hT
  have d : (1-8*X)*(4*X*(1+X))*derivative ℚ V -
      ((1+2*X)*(1-8*X)-8*(2*X*(1+X)))*V - (2*X-1)*(1-8*X)*W = 0 := by
    simp only [hv, Derivation.leibniz, smul_eq_mul] at c ⊢
    linear_combination T*c + W*(2*X*(1+X))*a + (2*X-1)*W*hT
  have b1 := congrArg (derivative ℚ) b
  have b2 := congrArg (derivative ℚ) b1
  have b3 := congrArg (derivative ℚ) b2
  have a1 := congrArg (derivative ℚ) a
  have a2 := congrArg (derivative ℚ) a1
  have c1 := congrArg (derivative ℚ) c
  have c2 := congrArg (derivative ℚ) c1
  have d1 := congrArg (derivative ℚ) d
  have d2 := congrArg (derivative ℚ) d1
  simp only [Derivation.leibniz, smul_eq_mul,
    map_add, map_sub, map_zero, Derivation.map_one_eq_zero,
    derivative_X, dnum, mul_one, mul_zero, add_zero, zero_add, sub_zero] at b1 b2 b3 a1 a2 c1 c2 d1 d2
  have ode : (2 * X ^ 3 - 22 * X ^ 4 - 24 * X ^ 5 + 512 * X ^ 6 + 512 * X ^ 7) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (X ^ 2 - 32 * X ^ 3 + 120 * X ^ 4 + 448 * X ^ 5 + 1024 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-2 * X ^ 2 - 48 * X ^ 3 + 96 * X ^ 4 - 128 * X ^ 5) * derivative ℚ G + (8 * X ^ 2 - 128 * X ^ 3 + 128 * X ^ 4) * G =
      2 * X ^ 2 - 32 * X ^ 3 + 32 * X ^ 4 := by
    have nz : (32*(X + 1)^2*(8*X - 1) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ nz
    linear_combination
      (8*X^3*(X + 1)^3*(4*X + 1)*(8*X - 1)^3) * b3 +
      (-8*X^3*(X + 1)^3*(4*X + 1)*(8*X - 1)^2) * a2 +
      (2*X^2*(X + 1)^2*(4*X + 1)*(8*X - 1)^2) * c2 +
      (2*X^2*(X + 1)^2*(4*X + 1)*(8*X - 1)^2) * d2 +
      (4*X^2*(X + 1)^2*(8*X - 1)^2*(128*X^3 + 72*X^2 + 24*X - 1)) * b2 +
      (-4*X^2*(X + 1)^2*(8*X - 1)*(32*X^3 - 48*X^2 - 1)) * a1 +
      (-3*X*(X + 1)*(8*X - 1)*(64*X^3 + 80*X^2 + 6*X - 1)) * c1 +
      (-3*X*(X + 1)*(8*X - 1)*(64*X^3 + 64*X^2 + 2*X - 1)) * d1 +
      (-8*X^2*(X + 1)^2*(8*X - 1)*(64*X^3 - 48*X^2 + 24*X + 1)) * b1 +
      (8*X^2*(X + 1)^2*(8*X - 1)*(16*X^2 - 16*X + 1)) * a +
      (3*(640*X^5 + 1568*X^4 + 808*X^3 - 50*X^2 - 10*X + 1)) * c +
      (3*(640*X^5 + 1120*X^4 + 440*X^3 - 78*X^2 - 10*X + 1)) * d +
      (32*X^2*(X + 1)^2*(8*X - 1)*(16*X^2 - 16*X + 1)) * b
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|_|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] <;>
    linear_combination e

end ParentA218045


namespace Lane2A218045
open OMA.S_oeis_a218045_c2

abbrev P := BinTree × List Bool

def lft : BinTree → BinTree
  | .leaf => .leaf
  | .node l _ => l

def rgt : BinTree → BinTree
  | .leaf => .leaf
  | .node _ r => r

def IsNode : BinTree → Prop
  | .leaf => False
  | .node _ _ => True

theorem leaves_pos : ∀ t : BinTree, 1 ≤ leaves t
  | .leaf => le_refl 1
  | .node l _ => by have := leaves_pos l; simp only [leaves]; omega

/-- Size `n` pairs satisfying `A`. -/
def Sz (n : ℕ) (A : P → Prop) (p : P) : Prop := leaves p.1 = n ∧ p.2.length = n ∧ A p

theorem szLen {n : ℕ} {A : P → Prop} {p : P} (h : Sz n A p) : p.2.length = n := h.2.1

def split (p : P) : P × P :=
  ((lft p.1, p.2.take (leaves (lft p.1))), (rgt p.1, p.2.drop (leaves (lft p.1))))

def join (q : P × P) : P := (.node q.1.1 q.2.1, q.1.2 ++ q.2.2)

def NodeQ (A B : P → Prop) (p : P) : Prop := IsNode p.1 ∧ A (split p).1 ∧ B (split p).2

theorem split_join (q : P × P) (h : q.1.2.length = leaves q.1.1) : split (join q) = q := by
  obtain ⟨⟨l, v⟩, ⟨r, w⟩⟩ := q
  simp only at h
  simp [split, join, lft, rgt, List.take_left' h, List.drop_left' h]

theorem join_split (p : P) (h : IsNode p.1) : join (split p) = p := by
  obtain ⟨t, v⟩ := p
  cases t with
  | leaf => exact h.elim
  | node l r => simp [split, join, lft, rgt]

theorem leaves_node_of (p : P) (h : IsNode p.1) : leaves p.1 = leaves (lft p.1) + leaves (rgt p.1) := by
  obtain ⟨t, v⟩ := p
  cases t with
  | leaf => exact h.elim
  | node l r => rfl

variable (n : ℕ) (A B : P → Prop)

abbrev L := {p : P // Sz (n + 2) (NodeQ A B) p}

abbrev Fib (i : Fin (n + 1)) := {q : P × P // Sz (i + 1) A q.1 ∧ Sz (n + 1 - i) B q.2}

def idx (p : L n A B) : Fin (n + 1) :=
  ⟨leaves (lft p.1.1) - 1, by
    have hn : IsNode p.1.1 := by obtain ⟨-, -, hn, -⟩ := p.2; exact hn
    have h := leaves_node_of p.1 hn
    have := leaves_pos (rgt p.1.1)
    have := p.2.1
    omega⟩

def fibEquiv (i : Fin (n + 1)) : {p : L n A B // idx n A B p = i} ≃ Fib n A B i where
  toFun p := ⟨split p.1.1, by
    obtain ⟨⟨p, hs⟩, hi⟩ := p
    obtain ⟨h1, h2, hn, hA, hB⟩ := hs
    have hl := leaves_node_of p hn
    have hlp := leaves_pos (lft p.1)
    have hi' : leaves (lft p.1) - 1 = i := congrArg Fin.val hi
    refine ⟨⟨?_, ?_, hA⟩, ⟨?_, ?_, hB⟩⟩
    · show leaves (lft p.1) = i + 1; omega
    · show (p.2.take (leaves (lft p.1))).length = i + 1
      rw [List.length_take]; omega
    · show leaves (rgt p.1) = n + 1 - i; omega
    · show (p.2.drop (leaves (lft p.1))).length = n + 1 - i
      rw [List.length_drop]; omega⟩
  invFun q := ⟨⟨join q.1, by
    obtain ⟨q, ⟨h1, h2, hA⟩, ⟨h3, h4, hB⟩⟩ := q
    have hi := i.isLt
    have e := split_join q (by rw [h2, h1])
    refine ⟨?_, ?_, trivial, ?_, ?_⟩
    · show leaves q.1.1 + leaves q.2.1 = n + 2; omega
    · show (q.1.2 ++ q.2.2).length = n + 2; rw [List.length_append]; omega
    · rw [e]; exact hA
    · rw [e]; exact hB⟩, by
    obtain ⟨q, ⟨h1, h2, hA⟩, ⟨h3, h4, hB⟩⟩ := q
    have e := split_join q (by rw [h2, h1])
    apply Fin.ext
    show leaves (lft (join q).1) - 1 = i
    have : lft (join q).1 = q.1.1 := rfl
    rw [this, h1]; omega⟩
  left_inv p := by
    obtain ⟨⟨p, hs⟩, hi⟩ := p
    apply Subtype.ext; apply Subtype.ext
    exact join_split p hs.2.2.1
  right_inv q := by
    obtain ⟨q, ⟨h1, h2, hA⟩, _⟩ := q
    apply Subtype.ext
    exact split_join q (by rw [h2, h1])

def decomp : L n A B ≃ Σ i : Fin (n + 1), Fib n A B i :=
  (Equiv.sigmaFiberEquiv (idx n A B)).symm.trans (Equiv.sigmaCongrRight (fibEquiv n A B))

def fibProd (i : Fin (n + 1)) : Fib n A B i ≃ {p // Sz (i + 1) A p} × {p // Sz (n + 1 - i) B p} :=
  Equiv.subtypeProdEquivProd

end Lane2A218045

namespace Lane2A218045
open OMA.S_oeis_a218045_c2 Finset

theorem leaf_of_leaves_one : ∀ t : BinTree, leaves t = 1 → t = .leaf
  | .leaf, _ => rfl
  | .node l r, h => by
    have := leaves_pos l; have := leaves_pos r; simp only [leaves] at h; omega

theorem isNode_of_two (t : BinTree) (h : 2 ≤ leaves t) : IsNode t := by
  cases t with
  | leaf => simp [leaves] at h
  | node l r => trivial

theorem one_form (p : P) (h1 : leaves p.1 = 1) (h2 : p.2.length = 1) :
    p = (.leaf, [p.2.headD false]) := by
  obtain ⟨t, v⟩ := p
  simp only at h1 h2
  rw [leaf_of_leaves_one t h1]
  match v, h2 with
  | [a], _ => rfl

abbrev All (n : ℕ) := {p : P // Sz n (fun _ => True) p}

theorem finite_all : ∀ n, Finite (All n)
  | 0 => by
    refine @Finite.of_subsingleton _ ⟨fun p => ?_⟩
    have := leaves_pos p.1.1; have := p.2.1; omega
  | 1 => by
    refine Finite.of_injective (fun p : All 1 => p.1.2.headD false) ?_
    intro p q h
    apply Subtype.ext
    rw [one_form p.1 p.2.1 p.2.2.1, one_form q.1 q.2.1 q.2.2.1]
    simp only at h
    rw [h]
  | n + 2 => by
    have : ∀ i : Fin (n + 1), Finite (Fib n (fun _ => True) (fun _ => True) i) := fun i =>
      have := finite_all (i + 1)
      have := finite_all (n + 1 - i)
      Finite.of_equiv _ (fibProd n _ _ i).symm
    have e : All (n + 2) ≃ L n (fun _ => True) (fun _ => True) :=
      Equiv.subtypeEquivRight fun p => by
        constructor
        · rintro ⟨h1, h2, -⟩
          exact ⟨h1, h2, isNode_of_two _ (by omega), trivial, trivial⟩
        · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2, trivial⟩
    exact Finite.of_equiv _ ((e.trans (decomp n _ _)).symm)

instance finite_sz (n : ℕ) (A : P → Prop) : Finite {p : P // Sz n A p} :=
  have := finite_all n
  Finite.of_injective (fun p => (⟨p.1, p.2.1, p.2.2.1, trivial⟩ : All n)) (by
    intro p q h; apply Subtype.ext; exact congrArg (fun x : All n => x.1) h)

noncomputable def cnt (n : ℕ) (A : P → Prop) : ℕ := Nat.card {p : P // Sz n A p}

theorem card_L (n : ℕ) (A B : P → Prop) : Nat.card (L n A B) =
    ∑ i ∈ range (n + 1), cnt (i + 1) A * cnt (n + 1 - i) B := by
  have : ∀ i : Fin (n + 1), Finite (Fib n A B i) := fun i =>
    Finite.of_equiv _ (fibProd n A B i).symm
  rw [Nat.card_congr (decomp n A B), Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i => cnt (i + 1) A * cnt (n + 1 - i) B)]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Nat.card_congr (fibProd n A B i), Nat.card_prod]
  rfl

theorem cnt_step (n : ℕ) (C A B : P → Prop)
    (h : ∀ p : P, IsNode p.1 → (C p ↔ A (split p).1 ∧ B (split p).2)) :
    cnt (n + 2) C = ∑ i ∈ range (n + 1), cnt (i + 1) A * cnt (n + 1 - i) B := by
  rw [← card_L]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  constructor
  · rintro ⟨h1, h2, hc⟩
    have hn := isNode_of_two _ (by omega : 2 ≤ leaves p.1)
    exact ⟨h1, h2, hn, (h p hn).mp hc⟩
  · rintro ⟨h1, h2, hn, hab⟩
    exact ⟨h1, h2, (h p hn).mpr hab⟩

def Val (b : Bool) (p : P) : Prop := value p.1 p.2 = b

theorem value_split (p : P) (hn : IsNode p.1) :
    value p.1 p.2 = (!(value (split p).1.1 (split p).1.2) || value (split p).2.1 (split p).2.2) := by
  obtain ⟨t, v⟩ := p
  cases t with
  | leaf => exact hn.elim
  | node l r => rfl

theorem case3_split (p : P) (hn : IsNode p.1) :
    Case3 p.1 p.2 ↔ Val false (split p).1 ∧ Val false (split p).2 := by
  obtain ⟨t, v⟩ := p
  cases t with
  | leaf => exact hn.elim
  | node l r => rfl

theorem cnt_all_step (n : ℕ) : cnt (n + 2) (fun _ => True) =
    ∑ i ∈ range (n + 1), cnt (i + 1) (fun _ => True) * cnt (n + 1 - i) (fun _ => True) :=
  cnt_step n _ _ _ fun _ _ => by simp

theorem cnt_false_step (n : ℕ) : cnt (n + 2) (Val false) =
    ∑ i ∈ range (n + 1), cnt (i + 1) (Val true) * cnt (n + 1 - i) (Val false) :=
  cnt_step n _ _ _ fun p hn => by
    simp only [Val]; rw [value_split p hn]
    cases value (split p).1.1 (split p).1.2 <;> cases value (split p).2.1 (split p).2.2 <;> simp

theorem cnt_case3_step (n : ℕ) : cnt (n + 2) (fun p => Case3 p.1 p.2) =
    ∑ i ∈ range (n + 1), cnt (i + 1) (Val false) * cnt (n + 1 - i) (Val false) :=
  cnt_step n _ _ _ fun p hn => case3_split p hn

theorem cnt_split (n : ℕ) : cnt n (Val true) + cnt n (Val false) = cnt n (fun _ => True) := by
  have := finite_all n
  let e1 : {x : All n // value x.1.1 x.1.2 = true} ≃ {p // Sz n (Val true) p} :=
    { toFun := fun x => ⟨x.1.1, x.1.2.1, szLen x.1.2, x.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1, p.2.2.1, trivial⟩, p.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 : {x : All n // ¬ value x.1.1 x.1.2 = true} ≃ {p // Sz n (Val false) p} :=
    { toFun := fun x => ⟨x.1.1, x.1.2.1, szLen x.1.2, by simpa [Val] using x.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1, p.2.2.1, trivial⟩, by
        have := p.2.2.2; simp only [Val] at this; simp [this]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [cnt, cnt, cnt, ← Nat.card_congr e1, ← Nat.card_congr e2, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl _)]

theorem cnt_zero (A : P → Prop) : cnt 0 A = 0 := by
  rw [cnt, Nat.card_eq_zero]
  left
  exact ⟨fun p => by have := leaves_pos p.1.1; have := p.2.1; omega⟩

theorem cnt_val_one (b : Bool) : cnt 1 (Val b) = 1 := by
  rw [cnt, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun p q => ?_⟩, ⟨⟨(.leaf, [b]), rfl, rfl, rfl⟩⟩⟩
  obtain ⟨⟨t, v⟩, h1, h2, h3⟩ := p
  obtain ⟨⟨t', v'⟩, h1', h2', h3'⟩ := q
  simp only at h1 h2 h1' h2'
  have e := leaf_of_leaves_one t h1
  have e' := leaf_of_leaves_one t' h1'
  subst e e'
  simp only [Val, value] at h3 h3'
  apply Subtype.ext
  match v, v', h2, h2' with
  | [a], [c], _, _ =>
    simp only [List.headD_cons] at h3 h3'
    show ((BinTree.leaf, [a]) : P) = (BinTree.leaf, [c])
    rw [h3, h3']

theorem cnt_case3_one : cnt 1 (fun p => Case3 p.1 p.2) = 0 := by
  rw [cnt, Nat.card_eq_zero]
  left
  refine ⟨fun p => ?_⟩
  obtain ⟨⟨t, v⟩, h1, -, h3⟩ := p
  simp only at h1 h3
  rw [leaf_of_leaves_one t h1] at h3
  exact h3

theorem count_eq (n : ℕ) : count n = cnt n (fun p => Case3 p.1 p.2) := by
  rw [count, ← Nat.card_coe_set_eq]
  rfl

end Lane2A218045

namespace Lane2A218045
open OMA.S_oeis_a218045_c2 Finset PowerSeries

noncomputable def gS : ℚ⟦X⟧ := mk fun n => (cnt n (fun _ => True) : ℚ)
noncomputable def fS : ℚ⟦X⟧ := mk fun n => (cnt n (Val false) : ℚ)
noncomputable def kS : ℚ⟦X⟧ := mk fun n => (cnt n (fun p => Case3 p.1 p.2) : ℚ)

theorem conv (P Q : ℚ⟦X⟧) (hP : coeff 0 P = 0) (hQ : coeff 0 Q = 0) (n : ℕ) :
    coeff (n + 2) (P * Q) = ∑ i ∈ range (n + 1), coeff (i + 1) P * coeff (n + 1 - i) Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_succ']
  simp only [Nat.sub_self, hQ, mul_zero, add_zero, Nat.sub_zero, hP, zero_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [show n + 2 - (i + 1) = n + 1 - i by omega]

theorem coeff_one_mul (P Q : ℚ⟦X⟧) (hP : coeff 0 P = 0) (hQ : coeff 0 Q = 0) :
    coeff 1 (P * Q) = 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ, hP, hQ]

theorem coeff_zero_mul (P Q : ℚ⟦X⟧) (hP : coeff 0 P = 0) : coeff 0 (P * Q) = 0 := by
  simp [coeff_mul, hP]

theorem c0 (P Q : ℚ⟦X⟧) : coeff 0 (P * Q) = coeff 0 P * coeff 0 Q := by simp [coeff_mul]

theorem gS0 : coeff 0 gS = 0 := by simp [gS, cnt_zero]
theorem fS0 : coeff 0 fS = 0 := by simp [fS, cnt_zero]

theorem cnt_true (n : ℕ) : (cnt n (Val true) : ℚ) = coeff n gS - coeff n fS := by
  simp only [gS, fS, coeff_mk]
  rw [← cnt_split n]; push_cast; ring

theorem hg : gS = X + X + gS ^ 2 := by
  ext n
  rcases n with _ | _ | n
  · rw [map_add, map_add, sq, coeff_zero_mul _ _ gS0, gS0]; simp
  · rw [map_add, map_add, sq, coeff_one_mul _ _ gS0 gS0, coeff_X]
    simp only [gS, coeff_mk]
    rw [← cnt_split 1, cnt_val_one, cnt_val_one]; norm_num
  · rw [map_add, map_add, sq, conv _ _ gS0 gS0, coeff_X]
    simp only [gS, coeff_mk]
    rw [cnt_all_step]; push_cast; simp

theorem hf : fS = X + (gS - fS) * fS := by
  have h0 : coeff 0 (gS - fS) = 0 := by rw [map_sub, gS0, fS0, sub_zero]
  ext n
  rcases n with _ | _ | n
  · rw [map_add, coeff_zero_mul _ _ h0, fS0]; simp
  · rw [map_add, coeff_one_mul _ _ h0 fS0, coeff_X]
    simp only [fS, coeff_mk]
    rw [cnt_val_one]; norm_num
  · rw [map_add, conv _ _ h0 fS0, coeff_X]
    simp only [fS, coeff_mk]
    rw [cnt_false_step]; push_cast
    simp only [if_neg (show n + 2 ≠ 1 by omega), zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [cnt_true, map_sub]
    simp [fS]

theorem hk : kS = fS ^ 2 := by
  ext n
  rcases n with _ | _ | n
  · rw [sq, coeff_zero_mul _ _ fS0]; simp [kS, cnt_zero]
  · rw [sq, coeff_one_mul _ _ fS0 fS0]; simp [kS, cnt_case3_one]
  · rw [sq, conv _ _ fS0 fS0]
    simp only [kS, fS, coeff_mk]
    rw [cnt_case3_step]; push_cast; rfl

theorem sq_unique (A B : ℚ⟦X⟧) (h : A ^ 2 = B ^ 2) (h0 : coeff 0 A = coeff 0 B)
    (hne : coeff 0 A ≠ 0) : A = B := by
  have e : (A - B) * (A + B) = 0 := by linear_combination h
  rcases mul_eq_zero.mp e with h1 | h1
  · exact sub_eq_zero.mp h1
  · exfalso
    have := congrArg (coeff 0) h1
    rw [map_add, ← h0, map_zero] at this
    apply hne; linarith

theorem count_G (T W G : ℚ⟦X⟧) (h1 : T ^ 2 = 1 - 8 * X) (h2 : coeff 0 T = 1)
    (h3 : W ^ 2 = 2 + 2 * T + 8 * X) (h4 : coeff 0 W = 2) (h5 : 8 * G = 2 + 2 * T - (1 + T) * W)
    (n : ℕ) : (count n : ℚ) = coeff n G := by
  have eT : T = 1 - 2 * gS := by
    refine sq_unique _ _ ?_ ?_ (by rw [h2]; norm_num)
    · rw [h1]; linear_combination 4 * hg
    · rw [h2, map_sub, coeff_one, if_pos rfl, c0, gS0, mul_zero, sub_zero]
  subst eT
  have eW : W = 4 * fS + 1 + (1 - 2 * gS) := by
    refine sq_unique _ _ ?_ ?_ (by rw [h4]; norm_num)
    · rw [h3]; linear_combination (-16) * hf + 4 * hg
    · rw [h4, map_add, map_add, map_sub, coeff_one, if_pos rfl, c0, c0, fS0, gS0]; norm_num
  subst eW
  have e8 : (8 : ℚ⟦X⟧) * (G - fS ^ 2) = 0 := by linear_combination h5 - 8 * hf + 4 * hg
  have h8 : (8 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    rw [← map_ofNat (C (R := ℚ)) 8, coeff_zero_C, map_zero] at this
    norm_num at this
  have eG : G = fS ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp e8).resolve_left h8)
  rw [eG, ← hk, count_eq]
  simp [kS]

end Lane2A218045

theorem OMA.solution : type_of% @OMA.S_oeis_a218045_c2.main :=
  ⟨Lane2A218045.count_G, ParentA218045.parent_thm⟩
