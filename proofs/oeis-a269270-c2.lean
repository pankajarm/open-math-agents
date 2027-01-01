import OMAStatements.S_oeis_a269270_c2
import Mathlib

/-
Route. Cut an array into its top row (p, q) and the rest: the pairs of the array are the pair
(p, q), the pair of q with the next row's left entry, and the pairs of the rest (pairs_cons). So the
number C n x j of arrays with n + 1 rows, top-left entry x and j pairs totalling three obeys two
steps of the former edition's cell recursion `count`, and C n x j = count (2n + 1) x j. Summing over
x gives the former edition's a, and its proof of the three formulas (copied, credited) transfers.
-/

/-! The former edition's definitions (statement by @KoaOkano) and its merged proof
(proofs/oeis-a269270.lean on upstream main: @saintkim4's shorter proof, upstream PR 283484, after
@KoaOkano's first proof, PR 13634), copied word for word apart from the namespace and the name of
its final theorem. -/
namespace A269270P

open PowerSeries

abbrev Color := Fin 4
def colors : List Color := [0, 1, 2, 3]

/-- Number of suffixes with k more cells, previous color x, and exactly j matching edges. -/
def count : ℕ → Color → ℕ → ℕ
  | 0, _, j => if j=0 then 1 else 0
  | k+1, x, j => (colors.map fun y =>
      if x.val + y.val = 3 then
        match j with
        | 0 => 0
        | m+1 => count k y m
      else count k y j).sum

def a : ℕ → ℕ
  | 0 => 0
  | n+1 => (colors.map fun x => count (2*n+1) x 1).sum

lemma e (k : ℕ) : ∀ x, count k x 0 = 3^k := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih => intro x; rw [count]; fin_cases x <;> norm_num [colors,ih,pow_succ] <;> (try split_ifs) <;> omega
lemma s (k : ℕ) : ∀ x, count (k+1) x 1=(k+1)*3^k := by
  induction k with
  | zero => intro x; fin_cases x <;> decide
  | succ k ih => intro x; rw [count]; fin_cases x <;> norm_num [colors,e,ih,pow_succ] <;> (try split_ifs) <;> first | omega | ring
lemma f (n : ℕ) : a (n+1)=9^n*(8*n+4) := by
  simp only [a,colors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,s,Nat.add_zero]
  rw [pow_mul]; norm_num; ring
lemma r (n : ℕ) : a (n+3)+81*a (n+1)=18*a (n+2) := by
  rw [f (n+2),f n,f (n+1)]; simp only [pow_succ]; ring
lemma q (g : ℕ → ℚ) (h₀ : g 0=0) (h₁ : g 1=4) (h₂ : g 2=108)
    (hrec : ∀ j, g (j+3)+81*g (j+1)=18*g (j+2)) :
    (1-9*X)^2*(PowerSeries.mk g)=4*X*(1+9*X) := by
  have h : PowerSeries.mk g-C (18:ℚ)*(PowerSeries.mk g*X)+C (81:ℚ)*((PowerSeries.mk g*X)*X) =
      C (4:ℚ)*X + C (36:ℚ)*X^2 := by
    ext k
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num [coeff_C_mul,coeff_succ_mul_X,coeff_X,coeff_X_pow,coeff_zero_eq_constantCoeff,h₀,h₁,h₂]
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+3 := ⟨k-3,by omega⟩
      simp [coeff_C_mul,coeff_succ_mul_X,coeff_X_pow]
      linarith [hrec j]
  simp only [map_ofNat] at h
  linear_combination h
theorem former :
    (∀ n : ℕ, a (n+3)+81*a (n+1)=18*a (n+2)) ∧
    ((1-9*X)^2*(PowerSeries.mk (fun n => (a n : ℚ))) = 4*X*(1+9*X)) ∧
    ∀ n : ℕ, a (n+1) = 9^n*(8*n+4) :=
  ⟨r,q _ rfl (by exact_mod_cast f 0) (by exact_mod_cast f 1) fun j => by exact_mod_cast r j,f⟩

end A269270P

/-! The number of arrays equals the former edition's recursion. -/
namespace A269270L

open OMA.S_oeis_a269270_c2

theorem count_succ (k : ℕ) (x : Fin 4) (j : ℕ) :
    A269270P.count (k + 1) x j = ∑ y : Fin 4, if x.val + y.val = 3 then
      (if j = 0 then 0 else A269270P.count k y (j - 1)) else A269270P.count k y j := by
  rw [A269270P.count]
  cases j with
  | zero => simp [A269270P.colors, Fin.sum_univ_four, add_assoc]
  | succ m => simp [A269270P.colors, Fin.sum_univ_four, add_assoc]

theorem pairs_one (M : Fin 1 → Fin 2 → Fin 4) :
    pairs M = if (M 0 0).val + (M 0 1).val = 3 then 1 else 0 := by
  simp only [pairs, Fin.sum_univ_one, Fin.val_zero]
  simp

theorem pairs_cons {n : ℕ} (r : Fin 2 → Fin 4) (M : Fin (n + 1) → Fin 2 → Fin 4) :
    pairs (Fin.cons r M : Fin (n + 2) → Fin 2 → Fin 4) =
      (if (r 0).val + (r 1).val = 3 then 1 else 0) +
        ((if (r 1).val + (M 0 0).val = 3 then 1 else 0) + pairs M) := by
  unfold pairs
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  have h0 : (∑ i : Fin (n + 1), if i.val + 1 = 0 + 1 ∧ (r 1).val + (M i 0).val = 3 then 1 else 0)
      = if (r 1).val + (M 0 0).val = 3 then 1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  rw [h0]
  have h2 : ∀ i : Fin (n + 1),
      (∑ i' : Fin (n + 2), if i'.val = i.val + 1 + 1 ∧
        (M i 1).val + ((Fin.cons r M : Fin (n + 2) → Fin 2 → Fin 4) i' 0).val = 3 then 1 else 0) =
      ∑ i' : Fin (n + 1), if i'.val = i.val + 1 ∧ (M i 1).val + (M i' 0).val = 3 then 1 else 0 := by
    intro i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    simp
  simp only [h2]
  have hz : ¬ ((0 : ℕ) = 0 + 1) := by omega
  simp only [hz, false_and, if_false, zero_add]
  ring

theorem split {α : Type} [Fintype α] (G : α → Prop) [DecidablePred G] (c : Prop) [Decidable c]
    (F : α → ℕ) (j : ℕ) :
    (∑ m, if G m ∧ (if c then 1 else 0) + F m = j then 1 else 0) =
      if c then (if j = 0 then 0 else ∑ m, if G m ∧ F m = j - 1 then 1 else 0)
      else ∑ m, if G m ∧ F m = j then 1 else 0 := by
  by_cases hc : c
  · simp only [hc, if_true]
    cases j with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun m _ => ?_
      have : (1 + F m = k + 1) ↔ F m = k := by omega
      simp only [this]
  · simp [hc]

/-- Arrays with `n + 1` rows, top-left entry `x` and exactly `j` pairs totalling three. -/
def C (n : ℕ) (x : Fin 4) (j : ℕ) : ℕ :=
  ∑ M : Fin (n + 1) → Fin 2 → Fin 4, if M 0 0 = x ∧ pairs M = j then 1 else 0

theorem sum_rows {β : Type} [AddCommMonoid β] {n : ℕ} (g : (Fin (n + 2) → Fin 2 → Fin 4) → β) :
    ∑ M, g M = ∑ p : Fin 4, ∑ q : Fin 4, ∑ M' : Fin (n + 1) → Fin 2 → Fin 4,
      g (Fin.cons ![p, q] M') := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2 → Fin 4) (fun pr => g (Fin.cons pr.1 pr.2)) _
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  rw [← Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 4).symm
    (fun pq => ∑ M' : Fin (n + 1) → Fin 2 → Fin 4, g (Fin.cons ((piFinTwoEquiv fun _ => Fin 4).symm pq) M')) _
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  rfl

theorem C_zero (x : Fin 4) (j : ℕ) : C 0 x j = A269270P.count 1 x j := by
  rw [count_succ]
  unfold C
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2 → Fin 4))
    _ (fun r => if r 0 = x ∧ (if (r 0).val + (r 1).val = 3 then 1 else 0) = j then 1 else 0)
    (fun M => by simp [Equiv.funUnique, pairs_one])]
  rw [← Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 4).symm
    (fun pq => if pq.1 = x ∧ (if pq.1.val + pq.2.val = 3 then 1 else 0) = j then 1 else 0) _
    (fun pq => by simp)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [A269270P.count, true_and]
    by_cases h : x.val + y.val = 3
    · simp only [h, if_true]
      cases j with
      | zero => simp
      | succ k => simp
    · simp only [h, if_false]
      cases j with
      | zero => simp
      | succ k => simp
  · intro b _ hb
    simp [hb]
  · simp

theorem inner (n : ℕ) (q : Fin 4) (j : ℕ) :
    (∑ M' : Fin (n + 1) → Fin 2 → Fin 4,
      if (if q.val + (M' 0 0).val = 3 then 1 else 0) + pairs M' = j then 1 else 0) =
    ∑ y : Fin 4, if q.val + y.val = 3 then (if j = 0 then 0 else C n y (j - 1)) else C n y j := by
  have h : ∀ M' : Fin (n + 1) → Fin 2 → Fin 4,
      (if (if q.val + (M' 0 0).val = 3 then 1 else 0) + pairs M' = j then 1 else 0) =
      ∑ y : Fin 4, if M' 0 0 = y ∧ (if q.val + y.val = 3 then 1 else 0) + pairs M' = j then 1 else 0 := by
    intro M'
    rw [Finset.sum_eq_single (M' 0 0)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [split]
  rfl

theorem C_succ (n : ℕ) (x : Fin 4) (j : ℕ) :
    C (n + 1) x j = ∑ q : Fin 4, if x.val + q.val = 3 then
      (if j = 0 then 0 else ∑ y : Fin 4, if q.val + y.val = 3 then
        (if j - 1 = 0 then 0 else C n y (j - 1 - 1)) else C n y (j - 1))
      else ∑ y : Fin 4, if q.val + y.val = 3 then (if j = 0 then 0 else C n y (j - 1)) else C n y j := by
  show (∑ M : Fin (n + 2) → Fin 2 → Fin 4, if M 0 0 = x ∧ pairs M = j then 1 else 0) = _
  rw [sum_rows]
  simp only [pairs_cons, Fin.cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [true_and]
    have hs := split (fun _ : Fin (n + 1) → Fin 2 → Fin 4 => True) (x.val + q.val = 3)
      (fun M' => (if q.val + (M' 0 0).val = 3 then 1 else 0) + pairs M') j
    simp only [true_and] at hs
    refine hs.trans ?_
    simp only [inner]
  · intro b _ hb
    simp [hb]
  · simp

theorem C_eq (n : ℕ) : ∀ (x : Fin 4) (j : ℕ), C n x j = A269270P.count (2 * n + 1) x j := by
  induction n with
  | zero => exact C_zero
  | succ n ih =>
    intro x j
    rw [C_succ, show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, count_succ]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [count_succ, ih]

theorem a_eq (n : ℕ) : OMA.S_oeis_a269270_c2.a n = A269270P.a n := by
  unfold OMA.S_oeis_a269270_c2.a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  cases n with
  | zero => rfl
  | succ m =>
    simp only [A269270P.a, A269270P.colors, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [← C_eq, ← C_eq, ← C_eq, ← C_eq]
    unfold C
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    have : M 0 0 = 0 ∨ M 0 0 = 1 ∨ M 0 0 = 2 ∨ M 0 0 = 3 := by
      generalize M 0 0 = t; fin_cases t <;> simp
    rcases this with h | h | h | h <;> simp [h]

end A269270L

theorem OMA.solution : type_of% @OMA.S_oeis_a269270_c2.main := by
  have h : OMA.S_oeis_a269270_c2.a = A269270P.a := funext A269270L.a_eq
  rw [h]
  exact A269270P.former
