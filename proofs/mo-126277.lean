import OMAStatements.S_mo_126277

namespace OMA.P_mo_126277

open OMA.S_mo_126277

/-! ### Part 1: Non-negative partial sums -/

lemma part1 (f : Nat → Int) (hf : ∀ n : Nat, f n ≥ 0) (hf0 : f 0 > 0) :
    (∀ N : Nat, N ≥ 1 → partialSumNat f N ≥ f 0) ∧
    (∀ L : Int, IsSeriesLimit f L → L > 0) := by
  have hge : ∀ N : Nat, N ≥ 1 → partialSumNat f N ≥ f 0 := by
    intro N hN
    induction N with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp [partialSumNat]
      | succ m =>
        have h1 := ih (by omega)
        have h2 := hf (m + 1)
        change partialSumNat f (m + 1) + f (m + 1) ≥ f 0
        omega
  refine ⟨hge, fun L hL => ?_⟩
  have h1 := hL 1 (by omega)
  have h2 := hge 1 (by omega)
  omega

/-! ### Basic field lemmas for `OMA.S_mo_126277.Field` -/

lemma f_add_zero (F : Field) (x : F.K) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

lemma f_add_neg (F : Field) (x : F.K) : F.add x (F.neg x) = F.zero := by
  rw [F.add_comm, F.neg_add]

lemma f_mul_one (F : Field) (x : F.K) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

lemma f_right_distrib (F : Field) (x y z : F.K) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

lemma f_add_left_cancel (F : Field) {a b c : F.K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h1
  exact h1

lemma f_mul_zero (F : Field) (x : F.K) : F.mul x F.zero = F.zero := by
  have h : F.add (F.mul x F.zero) (F.mul x F.zero) = F.add (F.mul x F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, f_add_zero]
  exact f_add_left_cancel F h

lemma f_zero_mul (F : Field) (x : F.K) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, f_mul_zero]

lemma f_mul_neg (F : Field) (x y : F.K) : F.mul x (F.neg y) = F.neg (F.mul x y) := by
  apply f_add_left_cancel F (a := F.mul x y)
  rw [← F.left_distrib, f_add_neg, f_mul_zero, f_add_neg]

lemma f_neg_mul (F : Field) (x y : F.K) : F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

lemma f_eq_zero_of_mul_eq_zero (F : Field) {x y : F.K} (h : F.mul x y = F.zero) (hy : y ≠ F.zero) :
    x = F.zero := by
  have h1 := congrArg (fun z => F.mul (F.inv y) z) h
  rw [f_mul_zero, F.mul_comm x y, ← F.mul_assoc, F.inv_mul y hy, F.one_mul] at h1
  exact h1

lemma f_sub_ne_zero (F : Field) {x y : F.K} (h : x ≠ y) : F.add x (F.neg y) ≠ F.zero := by
  intro h0
  apply h
  have h1 := congrArg (fun z => F.add z y) h0
  rw [F.add_assoc, F.neg_add, f_add_zero, F.zero_add] at h1
  exact h1

/-! ### Part 2: Dedekind's linear independence of characters -/

lemma charSum_scale_sub (M : Monoid) (F : Field) (n : Nat)
    (c : Fin n → F.K) (χ : Fin n → Character M F) (s : F.K) (b a : M.M) :
    F.add (charSum M F n c χ (M.mul b a)) (F.neg (F.mul s (charSum M F n c χ a))) =
      charSum M F n (fun i => F.mul (c i) (F.add ((χ i).toFun b) (F.neg s))) χ a := by
  induction n with
  | zero =>
    simp only [charSum]
    rw [f_mul_zero, F.zero_add]
    apply f_add_left_cancel F (a := F.zero)
    rw [f_add_neg, F.zero_add]
  | succ k ih =>
    simp only [charSum]
    let ck := c ⟨k, Nat.lt_succ_self k⟩
    let χk := χ ⟨k, Nat.lt_succ_self k⟩
    have hih := ih (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => χ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [← hih]
    have hneg_add : ∀ x y : F.K, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
      intro x y
      apply f_add_left_cancel F (a := F.add x y)
      rw [f_add_neg]
      symm
      calc F.add (F.add x y) (F.add (F.neg x) (F.neg y))
          = F.add x (F.add (F.add y (F.neg y)) (F.neg x)) := by
              rw [F.add_assoc, F.add_comm (F.neg x) (F.neg y), ← F.add_assoc y]
        _ = F.add x (F.neg x) := by rw [f_add_neg, F.zero_add]
        _ = F.zero := f_add_neg F x
    rw [F.left_distrib, hneg_add]
    have hrearr : ∀ u v p q : F.K,
        F.add (F.add u v) (F.add p q) = F.add (F.add u p) (F.add v q) := by
      intro u v p q
      rw [F.add_assoc, ← F.add_assoc v p q, F.add_comm v p, F.add_assoc p v q, ← F.add_assoc]
    rw [hrearr]
    congr 1
    change F.add (F.mul ck (χk.toFun (M.mul b a))) (F.neg (F.mul s (F.mul ck (χk.toFun a)))) =
      F.mul (F.mul ck (F.add (χk.toFun b) (F.neg s))) (χk.toFun a)
    rw [χk.map_mul, ← F.mul_assoc ck, F.left_distrib ck, f_right_distrib,
      f_mul_neg, f_neg_mul, F.mul_comm s (F.mul ck (χk.toFun a)),
      F.mul_assoc ck (χk.toFun a) s, F.mul_comm (χk.toFun a) s, ← F.mul_assoc ck s (χk.toFun a)]

lemma charSum_zero_coeff (M : Monoid) (F : Field) (n : Nat)
    (c : Fin n → F.K) (χ : Fin n → Character M F) (hc : ∀ i, c i = F.zero) (a : M.M) :
    charSum M F n c χ a = F.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [charSum]
    rw [ih (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => χ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hc _),
      hc ⟨k, Nat.lt_succ_self k⟩, f_zero_mul, F.zero_add]

lemma part2 (M : Monoid) (F : Field) (n : Nat) (c : Fin n → F.K) (χ : Fin n → Character M F)
    (hdist : PairwiseDistinct χ) (hsum : ∀ a : M.M, charSum M F n c χ a = F.zero) :
    ∀ i : Fin n, c i = F.zero := by
  induction n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ k ih =>
    have hdist_k : PairwiseDistinct (fun i : Fin k => χ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      intro i j hij
      apply hdist ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      intro h
      exact hij (Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) h))
    have hci_zero : ∀ i : Fin k, c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = F.zero := by
      intro i
      have hne_idx : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      rcases hdist ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨k, Nat.lt_succ_self k⟩ hne_idx with ⟨b, hb⟩
      have hsum_k : ∀ a : M.M,
          charSum M F k
            (fun j : Fin k => F.mul (c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              (F.add ((χ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).toFun b)
                (F.neg ((χ ⟨k, Nat.lt_succ_self k⟩).toFun b))))
            (fun j : Fin k => χ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) a = F.zero := by
        intro a
        have h1 := charSum_scale_sub M F (k + 1) c χ ((χ ⟨k, Nat.lt_succ_self k⟩).toFun b) b a
        rw [hsum (M.mul b a), hsum a, f_mul_zero] at h1
        have hneg0 : F.neg F.zero = F.zero := by
          apply f_add_left_cancel F (a := F.zero)
          rw [f_add_neg, F.zero_add]
        rw [hneg0, F.zero_add] at h1
        simp only [charSum] at h1
        rw [f_add_neg, f_mul_zero, f_zero_mul, f_add_zero] at h1
        exact h1.symm
      have hmul0 := ih _ _ hdist_k hsum_k i
      exact f_eq_zero_of_mul_eq_zero F hmul0 (f_sub_ne_zero F hb)
    have hck_zero : c ⟨k, Nat.lt_succ_self k⟩ = F.zero := by
      have h1 := hsum M.one
      simp only [charSum] at h1
      rw [charSum_zero_coeff M F k _ _ hci_zero M.one, F.zero_add,
        (χ ⟨k, Nat.lt_succ_self k⟩).map_one, f_mul_one] at h1
      exact h1
    intro i
    by_cases hik : i.val < k
    · exact hci_zero ⟨i.val, hik⟩
    · have hik' : i.val = k := by have := i.isLt; omega
      have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik'
      rw [heq]
      exact hck_zero

/-! ### Part 3: Non-vanishing of Eisenstein constant term -/

lemma part3 (M : Monoid) (F : Field) (m : Nat) (E : ConstantTermData M F m) :
    ∃ a : M.M, charSum M F (m + 1) E.coeff E.char a ≠ F.zero := by
  exact Classical.byContradiction fun h => by
    have hall : ∀ a : M.M, charSum M F (m + 1) E.coeff E.char a = F.zero := fun a =>
      Classical.byContradiction fun hne => h ⟨a, hne⟩
    exact E.leading_ne_zero (part2 M F (m + 1) E.coeff E.char E.distinct hall ⟨0, Nat.zero_lt_succ m⟩)

end OMA.P_mo_126277

theorem OMA.solution : type_of% @OMA.S_mo_126277.main :=
  ⟨OMA.P_mo_126277.part1,
   OMA.P_mo_126277.part2,
   OMA.P_mo_126277.part3⟩
