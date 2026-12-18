import OMAStatements.S_mo_463421
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA.S_mo_463421

private lemma fzDelta_neg_neg (a b : Int) : fzDelta (-a) (-b) = - fzDelta a b := by
  unfold fzDelta
  split_ifs <;> first | omega | ring

private lemma fzDelta_comm (a b : Int) : fzDelta a b = fzDelta b a := by
  unfold fzDelta
  split_ifs <;> first | omega | ring

private lemma fzDelta_zero_left (b : Int) : fzDelta 0 b = 0 := by
  unfold fzDelta; split_ifs <;> omega

private lemma fzDelta_zero_right (a : Int) : fzDelta a 0 = 0 := by
  unfold fzDelta; split_ifs <;> omega

private lemma part1 :
    (∀ {n : Nat} (k : Fin n) (B : ExchangeMatrix n),
      IsSkewSymm B → IsSkewSymm (mutate k B)) ∧
    (∀ {n : Nat} (k : Fin n) (B : ExchangeMatrix n),
      IsSkewSymm B → mutate k (mutate k B) = B) ∧
    (∀ {n : Nat} (k l : Fin n) (B : ExchangeMatrix n),
      IsSkewSymm B → B k l = 0 → mutate k (mutate l B) = mutate l (mutate k B)) ∧
    (IsSkewSymm matA3 ∧ IsSkewSymm matCycle3 ∧ mutate ⟨1, by decide⟩ matA3 = matCycle3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k B ⟨hdiag, hskew⟩
    refine ⟨?_, ?_⟩
    · intro i
      simp only [mutate]
      split_ifs
      · rw [hdiag i]; ring
      · rw [hdiag i, hskew k i]
        unfold fzDelta; split_ifs <;> omega
    · intro i j
      simp only [mutate]
      by_cases h : i = k ∨ j = k
      · have h' : j = k ∨ i = k := h.symm
        rw [if_pos h', if_pos h, hskew i j]
      · have h' : ¬ (j = k ∨ i = k) := fun hx => h hx.symm
        rw [if_neg h', if_neg h, hskew i j, hskew k j, hskew i k, fzDelta_comm, fzDelta_neg_neg]
        ring
  · intro n k B _
    funext i j
    simp only [mutate]
    by_cases h : i = k ∨ j = k
    · rw [if_pos h, if_pos h]; ring
    · have hik : i ≠ k := fun hi => h (Or.inl hi)
      have hjk : j ≠ k := fun hj => h (Or.inr hj)
      rw [if_neg h, if_neg h]
      simp [fzDelta_neg_neg]
  · intro n k l B ⟨_, hskew⟩ hkl
    have hlk : B l k = 0 := by rw [hskew k l, hkl]; ring
    funext i j
    by_cases heq : k = l
    · subst heq; rfl
    · simp only [mutate]
      by_cases hik : i = k ∨ j = k
      · by_cases hil : i = l ∨ j = l
        · rw [if_pos hik, if_pos hil, if_pos hil, if_pos hik]
        · rw [if_pos hik, if_neg hil, if_neg hil, if_pos hik]
          rcases hik with rfl | rfl
          · simp [hkl, fzDelta_zero_left]
          · simp [hlk, fzDelta_zero_right]
      · by_cases hil : i = l ∨ j = l
        · rw [if_neg hik, if_pos hil, if_pos hil, if_neg hik]
          rcases hil with rfl | rfl
          · simp [hlk, fzDelta_zero_left]
          · simp [hkl, fzDelta_zero_right]
        · rw [if_neg hik, if_neg hil, if_neg hil, if_neg hik]
          have h1 : ¬ (i = l ∨ k = l) := by rintro (rfl | rfl); exact hil (Or.inl rfl); exact heq rfl
          have h2 : ¬ (k = l ∨ j = l) := by rintro (rfl | rfl); exact heq rfl; exact hil (Or.inr rfl)
          have h3 : ¬ (i = k ∨ l = k) := by rintro (rfl | rfl); exact hik (Or.inl rfl); exact heq rfl
          have h4 : ¬ (l = k ∨ j = k) := by rintro (rfl | rfl); exact heq rfl; exact hik (Or.inr rfl)
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, hlk, hkl,
              fzDelta_zero_right, fzDelta_zero_left, fzDelta_zero_right, fzDelta_zero_left]
          ring
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i; fin_cases i <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · funext i j; fin_cases i <;> fin_cases j <;> decide

private lemma rotate1_length {α : Type} (l : List α) : (rotate1 l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a rest => simp [rotate1]

private lemma rotateN_append {α : Type} (u v : List α) :
    rotateN u.length (u ++ v) = v ++ u := by
  induction u generalizing v with
  | nil => simp [rotateN]
  | cons a u ih =>
    simp only [List.length_cons, List.cons_append, rotateN, rotate1]
    have h := ih (v ++ [a])
    simpa [List.append_assoc] using h

private lemma rotateN_length_self {α : Type} (c : List α) : rotateN c.length c = c := by
  have h := rotateN_append c []
  simpa using h

private lemma rotateN_succ_right {α : Type} (n : Nat) (c : List α) :
    rotateN n (rotate1 c) = rotateN (n + 1) c := rfl

private lemma filter_length_range_shift (n : Nat) (P : Nat → Bool) (hwrap : P n = P 0) :
    ((List.range n).filter (fun i => P (i + 1))).length =
    ((List.range n).filter P).length := by
  cases n with
  | zero => rfl
  | succ m =>
    have h1 : (List.range (m + 1)).filter (fun i => P (i + 1)) =
        (List.range m).filter (fun i => P (i + 1)) ++ (if P (m + 1) then [m] else []) := by
      rw [List.range_succ, List.filter_append]
      simp only [List.filter]
      cases P (m + 1) <;> rfl
    have h2 : ((List.range (m + 1)).filter P).length =
        (if P 0 then 1 else 0) + ((List.range m).filter (fun i => P (i + 1))).length := by
      rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
      simp only [Function.comp_def, List.length_map]
      split_ifs <;> simp <;> omega
    rw [h1, List.length_append, h2, hwrap]
    split_ifs <;> simp <;> omega

private lemma foldl_add_shift {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a)]
    ring

private lemma part2 :
    (∀ (Q : Quiver) (e : Q.E) (c p : List Q.E),
      cycleDeriv Q e (rotate1 c) p = cycleDeriv Q e c p) ∧
    (∀ (Q : Quiver) (e : Q.E) (W₁ W₂ : Potential Q) (p : List Q.E),
      cyclicDeriv Q e (W₁ ++ W₂) p = cyclicDeriv Q e W₁ p + cyclicDeriv Q e W₂ p) ∧
    (∀ (Q : Quiver) (e : Q.E) (k : Int) (W : Potential Q) (p : List Q.E),
      cyclicDeriv Q e (W.map (fun t => (k * t.1, t.2))) p = k * cyclicDeriv Q e W p) ∧
    (∀ (Q : Quiver) (e1 e2 e3 : Q.E),
      e1 ≠ e2 → e2 ≠ e3 → e1 ≠ e3 →
      (cycleDeriv Q e1 [e1, e2, e3] [e2, e3] = 1 ∧
        ∀ p, p ≠ [e2, e3] → cycleDeriv Q e1 [e1, e2, e3] p = 0) ∧
      (cycleDeriv Q e2 [e1, e2, e3] [e3, e1] = 1 ∧
        ∀ p, p ≠ [e3, e1] → cycleDeriv Q e2 [e1, e2, e3] p = 0) ∧
      (cycleDeriv Q e3 [e1, e2, e3] [e1, e2] = 1 ∧
        ∀ p, p ≠ [e1, e2] → cycleDeriv Q e3 [e1, e2, e3] p = 0) ∧
      (∀ a p, a ≠ e1 → a ≠ e2 → a ≠ e3 → cycleDeriv Q a [e1, e2, e3] p = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q e c p
    letI : DecidableEq Q.E := Q.decE
    unfold cycleDeriv
    rw [rotate1_length]
    let P : Nat → Bool := fun i =>
      match rotateN i c with
      | a :: rest => decide (a = e ∧ rest = p)
      | [] => false
    have hwrap : P c.length = P 0 := by
      simp only [P, rotateN_length_self, rotateN]
    have hlen := filter_length_range_shift c.length P hwrap
    exact congrArg (fun n : Nat => (n : Int)) hlen
  · intro Q e W₁ W₂ p
    unfold cyclicDeriv
    rw [List.foldl_append, foldl_add_shift]
  · intro Q e k W p
    unfold cyclicDeriv
    rw [List.foldl_map]
    induction W with
    | nil => simp
    | cons t W ih =>
      simp only [List.foldl_cons, zero_add]
      rw [foldl_add_shift (fun x => k * x.1 * cycleDeriv Q e x.2 p) W,
          foldl_add_shift (fun x => x.1 * cycleDeriv Q e x.2 p) W]
      rw [ih]
      ring
  · intro Q e1 e2 e3 h12 h23 h13
    letI : DecidableEq Q.E := Q.decE
    have hrange : List.range ([e1, e2, e3].length) = [0, 1, 2] := rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · unfold cycleDeriv; simp [List.range_succ, rotateN, rotate1, h12.symm, h13.symm]
    · intro p hp
      unfold cycleDeriv; simp [List.range_succ, rotateN, rotate1, h12.symm, h13.symm, hp.symm]
    · unfold cycleDeriv; simp [List.range_succ, rotateN, rotate1, h12, h23.symm]
    · intro p hp
      unfold cycleDeriv; simp [List.range_succ, rotateN, rotate1, h12, h23.symm, hp.symm]
    · unfold cycleDeriv; simp [List.range_succ, rotateN, rotate1, h13, h23]
    · intro p hp
      unfold cycleDeriv; simp [List.range_succ, rotateN, rotate1, h13, h23, hp.symm]
    · intro a p ha1 ha2 ha3
      unfold cycleDeriv; simp [List.range_succ, rotateN, rotate1, ha1.symm, ha2.symm, ha3.symm]

section RingHelpers

variable (K : CommRing1)

private lemma K_add_zero (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private lemma K_add_left_cancel {a b c : K.Carrier} (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_comm (K.neg a) a, K.add_neg, K.zero_add, K.zero_add] at h1
  exact h1

private lemma K_mul_zero (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, K_add_zero]
  exact K_add_left_cancel K h

private lemma K_zero_mul (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, K_mul_zero]

private lemma K_mul_one (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private lemma K_right_distrib (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

end RingHelpers

private lemma part3 :
    (∀ (K : CommRing1),
      (∀ x y z : Cycle3Alg K, algMul (algMul x y) z = algMul x (algMul y z)) ∧
      (∀ x : Cycle3Alg K, algMul (algOne K) x = x ∧ algMul x (algOne K) = x) ∧
      (algAdd (algAdd (algE0 K) (algE1 K)) (algE2 K) = algOne K) ∧
      (algMul (algB K) (algA K) = algZero K ∧
       algMul (algC K) (algB K) = algZero K ∧
       algMul (algA K) (algC K) = algZero K) ∧
      (∀ x y : Cycle3Alg K, frobForm (algMul x y) = frobForm (algMul (nakayama y) x)) ∧
      (∀ x y : Cycle3Alg K, nakayama (algMul x y) = algMul (nakayama x) (nakayama y)) ∧
      (∀ x : Cycle3Alg K, nakayama (nakayama (nakayama x)) = x) ∧
      (∀ x : Cycle3Alg K, (∀ y : Cycle3Alg K, frobForm (algMul x y) = K.zero) → x = algZero K) ∧
      (∀ x : Cycle3Alg K, (∀ y : Cycle3Alg K, frobForm (algMul y x) = K.zero) → x = algZero K)) ∧
    (det3 cartanCycle3 = 2 ∧ det3 cartanA3 = 1) := by
  refine ⟨?_, by decide, by decide⟩
  intro K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x0, x1, x2, xa, xb, xc⟩ ⟨y0, y1, y2, ya, yb, yc⟩ ⟨z0, z1, z2, za, zb, zc⟩
    simp only [algMul, Cycle3Alg.mk.injEq]
    refine ⟨K.mul_assoc _ _ _, K.mul_assoc _ _ _, K.mul_assoc _ _ _, ?_, ?_, ?_⟩
    · rw [K.left_distrib, K_right_distrib, K.mul_assoc, K.mul_assoc, K.mul_assoc, K.add_assoc]
    · rw [K.left_distrib, K_right_distrib, K.mul_assoc, K.mul_assoc, K.mul_assoc, K.add_assoc]
    · rw [K.left_distrib, K_right_distrib, K.mul_assoc, K.mul_assoc, K.mul_assoc, K.add_assoc]
  · rintro ⟨x0, x1, x2, xa, xb, xc⟩
    simp only [algMul, algOne, K.one_mul, K_mul_one, K_zero_mul, K_mul_zero,
               K_add_zero, K.zero_add, and_self]
  · simp only [algAdd, algE0, algE1, algE2, algOne, K.zero_add, K_add_zero]
  · simp only [algMul, algA, algB, algC, algZero, K_zero_mul, K_mul_zero, K.zero_add, and_self]
  · rintro ⟨x0, x1, x2, xa, xb, xc⟩ ⟨y0, y1, y2, ya, yb, yc⟩
    simp only [frobForm, algMul, nakayama]
    rw [K.mul_comm y0 xa, K.mul_comm y1 xb, K.mul_comm y2 xc,
        K.mul_comm ya x1, K.mul_comm yb x2, K.mul_comm yc x0]
    -- LHS: ((x1*ya + xa*y0) + (x2*yb + xb*y1)) + (x0*yc + xc*y2)
    -- RHS: ((x0*yc + xa*y0) + (x1*ya + xb*y1)) + (x2*yb + xc*y2)
    set p1 := K.mul x1 ya; set q1 := K.mul xa y0
    set p2 := K.mul x2 yb; set q2 := K.mul xb y1
    set p3 := K.mul x0 yc; set q3 := K.mul xc y2
    have hrearr : ∀ u1 v1 u2 v2 u3 v3 : K.Carrier,
        K.add (K.add (K.add u1 v1) (K.add u2 v2)) (K.add u3 v3) =
        K.add (K.add (K.add u3 v1) (K.add u1 v2)) (K.add u2 v3) := by
      intro u1 v1 u2 v2 u3 v3
      have hsplit : ∀ a b c d : K.Carrier,
          K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
        intro a b c d
        rw [K.add_assoc, ← K.add_assoc b, K.add_comm b c, K.add_assoc c, ← K.add_assoc]
      rw [hsplit u1 v1 u2 v2, hsplit (K.add u1 u2) (K.add v1 v2) u3 v3]
      rw [hsplit u3 v1 u1 v2, hsplit (K.add u3 u1) (K.add v1 v2) u2 v3]
      congr 1
      rw [K.add_comm (K.add u1 u2) u3, ← K.add_assoc]
    rw [K.add_comm q1 p3, K.add_comm q2 p1, K.add_comm q3 p2]
    exact hrearr p1 q1 p2 q2 p3 q3
  · rintro ⟨x0, x1, x2, xa, xb, xc⟩ ⟨y0, y1, y2, ya, yb, yc⟩
    rfl
  · rintro ⟨x0, x1, x2, xa, xb, xc⟩
    rfl
  · rintro ⟨x0, x1, x2, xa, xb, xc⟩ h
    have h0 := h (algC K)
    have h1 := h (algA K)
    have h2 := h (algB K)
    have ha := h (algE0 K)
    have hb := h (algE1 K)
    have hc := h (algE2 K)
    simp only [frobForm, algMul, algA, algB, algC, algE0, algE1, algE2,
               K_mul_zero, K_mul_one, K.zero_add, K_add_zero] at h0 h1 h2 ha hb hc
    simp only [algZero, Cycle3Alg.mk.injEq]
    exact ⟨h0, h1, h2, ha, hb, hc⟩
  · rintro ⟨x0, x1, x2, xa, xb, xc⟩ h
    have h0 := h (algA K)
    have h1 := h (algB K)
    have h2 := h (algC K)
    have ha := h (algE1 K)
    have hb := h (algE2 K)
    have hc := h (algE0 K)
    simp only [frobForm, algMul, algA, algB, algC, algE0, algE1, algE2,
               K_zero_mul, K.one_mul, K.zero_add, K_add_zero] at h0 h1 h2 ha hb hc
    simp only [algZero, Cycle3Alg.mk.injEq]
    exact ⟨h0, h1, h2, ha, hb, hc⟩

end OMA.S_mo_463421

theorem OMA.solution : type_of% @OMA.S_mo_463421.main :=
  ⟨OMA.S_mo_463421.part1,
   OMA.S_mo_463421.part2,
   OMA.S_mo_463421.part3⟩
