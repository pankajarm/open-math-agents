import OMAStatements.S_mo_324666_c2
import Mathlib

namespace P324666
open Matrix OMA.S_mo_324666_c2

variable {R : Type} [CommRing R] {n : ℕ}

lemma half (φ : Fin n → Fin n → R) (hs : ∀ i j, φ i j = φ j i) (hd : ∀ i, φ i i = 0) :
    2 * ∑ p : Pairs n, φ p.1.1 p.1.2 = ∑ i, ∑ j, φ i j := by
  have h1 : ∑ p : Pairs n, φ p.1.1 p.1.2 = ∑ i, ∑ j, if i < j then φ i j else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if i < j then φ i j else 0),
      ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
      (by simp) (fun p => φ p.1 p.2)).symm
  have h2 : ∑ i, ∑ j, (if i < j then φ i j else 0) = ∑ i, ∑ j, if j < i then φ i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [h1, h2, ← h2]
  nth_rewrite 2 [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp [hd]
  · simp [h, h.not_gt]

/-- the kernel of `extSq` on all index pairs -/
def K (X : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) : R :=
  X i k * (1 : Matrix (Fin n) (Fin n) R) j l + (1 : Matrix (Fin n) (Fin n) R) i k * X j l -
    X i l * (1 : Matrix (Fin n) (Fin n) R) j k - (1 : Matrix (Fin n) (Fin n) R) i l * X j k

lemma K1 (X : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) : K X j i k l = -K X i j k l := by
  unfold K; ring
lemma K2 (X : Matrix (Fin n) (Fin n) R) (i j k l : Fin n) : K X i j l k = -K X i j k l := by
  unfold K; ring
lemma K3 (X : Matrix (Fin n) (Fin n) R) (i k l : Fin n) : K X i i k l = 0 := by
  unfold K; ring
lemma K4 (X : Matrix (Fin n) (Fin n) R) (i j k : Fin n) : K X i j k k = 0 := by
  unfold K; ring

lemma contr (X : Matrix (Fin n) (Fin n) R) (k i : Fin n) :
    ∑ j, K X k j i j = (n - 2) * X k i + (1 : Matrix (Fin n) (Fin n) R) k i * X.trace := by
  have e1 : ∑ j, X k j * (1 : Matrix (Fin n) (Fin n) R) j i = X k i := by
    simp [Matrix.one_apply]
  have e2 : ∑ j, (1 : Matrix (Fin n) (Fin n) R) k j * X j i = X k i := by
    simp [Matrix.one_apply]
  unfold K
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, e2,
    ← Finset.mul_sum]
  simp only [Matrix.one_apply_eq, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Matrix.trace, Matrix.diag_apply, ← Finset.mul_sum]
  ring

lemma tr_ext (X : Matrix (Fin n) (Fin n) R) : 2 * (extSq X).trace = 2 * ((n - 1) * X.trace) := by
  have h := half (fun i j => K X i j i j) (fun i j => by rw [K1, K2, neg_neg]) (fun i => K3 X i i i)
  have e : (extSq X).trace = ∑ p : Pairs n, K X p.1.1 p.1.2 p.1.1 p.1.2 := rfl
  rw [e, h]
  simp only [contr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have : ∑ i, X i i = X.trace := rfl
  rw [this]
  simp only [Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

lemma sw12 (φ : Fin n → Fin n → Fin n → Fin n → R) :
    ∑ i, ∑ j, ∑ k, ∑ l, φ i j k l = ∑ i, ∑ j, ∑ k, ∑ l, φ j i k l := Finset.sum_comm

lemma sw34 (φ : Fin n → Fin n → Fin n → Fin n → R) :
    ∑ i, ∑ j, ∑ k, ∑ l, φ i j k l = ∑ i, ∑ j, ∑ k, ∑ l, φ i j l k :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma four (X : Matrix (Fin n) (Fin n) R) :
    ∑ i, ∑ j, ∑ k, ∑ l, K X i j k l * K X k l i j =
      4 * ((n - 2) * (X * X).trace + X.trace ^ 2) := by
  let a : Fin n → Fin n → Fin n → Fin n → R := fun i j k l =>
    X i k * (1 : Matrix (Fin n) (Fin n) R) j l * K X k l i j
  have h0 : ∀ i j k l, K X i j k l * K X k l i j =
      a i j k l + a j i l k + a i j l k + a j i k l := by
    intro i j k l
    have e1 : K X l k j i = K X k l i j := by rw [K1, K2, neg_neg]
    have e2 : K X l k i j = -K X k l i j := K1 _ _ _ _ _
    have e3 : K X k l j i = -K X k l i j := K2 _ _ _ _ _
    simp only [a, e1, e2, e3]
    conv_lhs => rw [K]
    ring
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, a i j k l = (n - 2) * (X * X).trace + X.trace ^ 2 := by
    have q : ∀ i k, ∑ j, ∑ l, a i j k l =
        (n - 2) * (X i k * X k i) + X i k * (1 : Matrix (Fin n) (Fin n) R) k i * X.trace := by
      intro i k
      have : ∑ j, ∑ l, a i j k l = X i k * ∑ j, K X k j i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [a, Matrix.one_apply]
      rw [this, contr]; ring
    have q2 : ∑ i, ∑ j, ∑ k, ∑ l, a i j k l = ∑ i, ∑ k, ∑ j, ∑ l, a i j k l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [q2]
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have q3 : ∑ i, ∑ k, X i k * X k i = (X * X).trace := rfl
    have q4 : ∑ i, ∑ k, X i k * (1 : Matrix (Fin n) (Fin n) R) k i = X.trace := by
      simp [Matrix.one_apply, Matrix.trace]
    rw [q3, q4]; ring
  simp only [h0, Finset.sum_add_distrib]
  rw [← sw12 (fun i j k l => a i j l k), ← sw12 (fun i j k l => a i j k l),
    ← sw34 (fun i j k l => a i j k l), h1]
  ring

lemma tr_ext2 (X : Matrix (Fin n) (Fin n) R) : 4 * (extSq X * extSq X).trace =
    4 * ((n - 2) * (X * X).trace + X.trace ^ 2) := by
  have h1 : ∀ i j, 2 * ∑ q : Pairs n, K X i j q.1.1 q.1.2 * K X q.1.1 q.1.2 i j =
      ∑ k, ∑ l, K X i j k l * K X k l i j := fun i j =>
    half (fun k l => K X i j k l * K X k l i j) (fun k l => by rw [K2 X i j l k, K1 X l k]; ring)
      (fun k => by rw [K4, zero_mul])
  have h2 := half (fun i j => ∑ k, ∑ l, K X i j k l * K X k l i j)
    (fun i j => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [K1 X j i, K2 X k l j i]; ring)
    (fun i => by simp [K3])
  have e : (extSq X * extSq X).trace =
      ∑ p : Pairs n, ∑ q : Pairs n, K X p.1.1 p.1.2 q.1.1 q.1.2 * K X q.1.1 q.1.2 p.1.1 p.1.2 := rfl
  rw [← four, ← h2, e]
  simp only [← h1]
  rw [← Finset.mul_sum]; ring

lemma adGl_kron (A : Matrix (Fin n) (Fin n) R) :
    adGl A = kroneckerMap (· * ·) A 1 - kroneckerMap (· * ·) 1 A.transpose := by
  ext p q; rfl

lemma tr_ad (A : Matrix (Fin n) (Fin n) R) : (adGl A).trace = 0 := by
  rw [adGl_kron, trace_sub, trace_kronecker, trace_kronecker, trace_transpose]; ring

lemma tr_ad2 (A : Matrix (Fin n) (Fin n) R) :
    (adGl A * adGl A).trace = 2 * n * (A * A).trace - 2 * A.trace ^ 2 := by
  rw [adGl_kron, sub_mul, mul_sub, mul_sub, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, trace_sub, trace_sub, trace_sub, trace_kronecker,
    trace_kronecker, trace_kronecker, trace_kronecker, ← transpose_mul]
  simp only [one_mul, mul_one, trace_transpose, trace_one, Fintype.card_fin]
  ring

lemma ad_act (A Y : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * Y - Y * A) i j = ∑ q, adGl A (i, j) q * Y q.1 q.2 := by
  rw [Fintype.sum_prod_type]
  simp only [adGl, sub_mul, Finset.sum_sub_distrib]
  rw [Matrix.sub_apply]
  congr 1
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.one_apply]
  · rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.one_apply, mul_comm]

variable [Algebra ℚ R]

lemma canc (m : ℕ) (hm : m ≠ 0) {a b : R} (h : (m : R) * a = m * b) : a = b := by
  have h1 : IsUnit (m : R) := by
    have h2 : IsUnit (m : ℚ) := isUnit_iff_ne_zero.2 (by exact_mod_cast hm)
    simpa using h2.map (algebraMap ℚ R)
  exact h1.mul_left_cancel h

lemma two_c2 {ι : Type} [Fintype ι] (F : Matrix ι ι R) :
    2 * c2 F = F.trace ^ 2 - (F * F).trace := by
  unfold c2
  have h : (2 : R) = algebraMap ℚ R 2 := (map_ofNat _ 2).symm
  rw [Algebra.smul_def, ← mul_assoc, h, ← map_mul]
  norm_num

lemma ext_c2 (X : Matrix (Fin n) (Fin n) R) (h : X.trace = 0) :
    c2 (extSq X) = (n - 2) * c2 X := by
  have h1 : (extSq X).trace = 0 := by
    have := tr_ext X
    rw [h, mul_zero] at this
    exact canc 2 (by norm_num) (by exact_mod_cast this)
  have h2 : (extSq X * extSq X).trace = (n - 2) * (X * X).trace + X.trace ^ 2 :=
    canc 4 (by norm_num) (by exact_mod_cast tr_ext2 X)
  refine canc 2 (by norm_num) ?_
  push_cast
  have h3 := two_c2 (extSq X)
  have h4 := two_c2 X
  rw [h1, h2] at h3
  rw [h] at h3 h4
  linear_combination h3 - (n - 2) * h4

lemma ad_c2 (A : Matrix (Fin n) (Fin n) R) :
    c2 (adGl A) = 2 * n * c2 A - (n - 1) * A.trace ^ 2 := by
  refine canc 2 (by norm_num) ?_
  push_cast
  have h3 := two_c2 (adGl A)
  have h4 := two_c2 A
  rw [tr_ad, tr_ad2] at h3
  linear_combination h3 - 2 * n * h4

omit [Algebra ℚ R] in
lemma ext_act (X Y : Matrix (Fin n) (Fin n) R) (hX : X.transpose = -X) (hY : Y.transpose = -Y)
    (i j : Fin n) : 2 * (X * Y - Y * X) i j = 2 * ∑ q : Pairs n, K X i j q.1.1 q.1.2 * Y q.1.1 q.1.2 := by
  have x : ∀ a b, X a b = -X b a := fun a b => congrFun (congrFun hX b) a
  have y : ∀ a b, Y a b = -Y b a := fun a b => congrFun (congrFun hY b) a
  rw [half (fun k l => K X i j k l * Y k l) (fun k l => by rw [K2 X i j l k, y l k]; ring)
    (fun k => by rw [K4, zero_mul])]
  have e : ∑ k, ∑ l, K X i j k l * Y k l = ∑ k, X i k * Y k j + ∑ k, X j k * Y i k
      - ∑ k, X i k * Y j k - ∑ k, X j k * Y k i := by
    unfold K
    simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp [Matrix.one_apply]
        · simp [Matrix.one_apply, ← Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Matrix.one_apply]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.one_apply]
  rw [e, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, mul_sub, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [y j k, x k j, y k i]; ring

end P324666

open P324666 Matrix OMA.S_mo_324666_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_324666_c2.main := by
  intro R _ _
  have h4 : ∀ (S : Type) [CommRing S] [Algebra ℚ S] (A : Matrix (Fin 4) (Fin 4) S), A.trace = 0 →
      c2 (adGl A) = 4 * c2 (extSq A) := by
    intro S _ _ A h
    rw [ad_c2, ext_c2 A h, h]; push_cast; ring
  refine ⟨fun n A => ⟨fun Y i j => ad_act A Y i j, ad_c2 A⟩, h4 R, ?_, ?_⟩
  · intro X hX
    refine ⟨fun Y hY p => ?_, ?_⟩
    · exact canc 2 (by norm_num) (by exact_mod_cast ext_act X Y hX hY p.1.1 p.1.2)
    · have h : X.trace = 0 := by
        have h1 := congrArg Matrix.trace hX
        rw [trace_transpose, trace_neg] at h1
        refine canc 2 (by norm_num) ?_
        push_cast
        linear_combination h1
      rw [ext_c2 X h, p1]; push_cast; ring
  · have h0 : (Matrix.diagonal ![(1 : ℚ), -1, 0, 0]).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_succ]
    have h1 : c2 (Matrix.diagonal ![(1 : ℚ), -1, 0, 0]) = -1 := by
      rw [c2, h0, diagonal_mul_diagonal]
      norm_num [Matrix.trace, Fin.sum_univ_succ]
    refine ⟨Matrix.diagonal ![(1 : ℚ), -1, 0, 0], h0, ?_, ?_⟩ <;>
      rw [h4 ℚ _ h0, p1, ext_c2 _ h0, h1] <;> norm_num
