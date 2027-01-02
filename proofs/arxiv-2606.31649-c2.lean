import OMAStatements.S_arxiv_2606_31649_c2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open Finset OMA.S_arxiv_2606_31649_c2
namespace KummerSample

variable {m n : ℕ}

private def syndrome (A : Patterns n m) (x : Bits n) : Bits m :=
  fun j => ∑ i, x i * A i j

private def fiber (A : Patterns n m) (y : Bits m) : ℕ :=
  ∑ x : Bits n, if syndrome A x = y then 1 else 0

private lemma bit (b : ZMod 2) : b = 0 ∨ b = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b

private lemma sign_add (q : ℕ) (b c : ZMod 2) :
    signAt q (b+c) = signAt q b * signAt q c := by
  rcases bit b with rfl|rfl <;> rcases bit c with rfl|rfl <;>
    simp [signAt, show (1:ZMod 2) + 1 = 0 by decide]

private lemma sign_one (q : ℕ) (hq : 2 < q) (b : ZMod 2) : signAt q b = 1 ↔ b = 0 := by
  have ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have hh : ((2 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact (congrArg (fun z : ZMod q => z + 1) h.symm).trans (neg_add_cancel 1)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hq) ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  by_cases h : b = 0 <;> simp [signAt,h,ne]

private lemma euler {q : Fin m → ℕ} {p : Fin n → ℕ} {A : Patterns n m}
    (h : Realizes q p A) (x : Bits n) (j : Fin m) :
    (∏ i, (p i : ZMod (q j)) ^ (x i).val) ^ ((q j - 1) / 2) =
      signAt (q j) (syndrome A x j) := by
  unfold syndrome
  rw [← prod_pow]
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [signAt]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sign_add, ih]
    congr 1
    rcases bit (x i) with he|he
    · simp [he,signAt]
    · simpa [he, show (1 : ZMod 2).val = 1 by decide] using (h.2.2 i j).2

private lemma identify {q : Fin m → ℕ} {p : Fin n → ℕ} {A : Patterns n m}
    (hq : ∀ j, (q j).Prime ∧ 2 < q j) (h : Realizes q p A) :
    sel q p = fiber A 0 := by
  classical
  unfold sel fiber
  apply sum_congr rfl
  intro x _
  have he : passes q p x ↔ syndrome A x = 0 := by
    simp only [passes, euler h, sign_one _ (hq _).2, funext_iff, Pi.zero_apply]
  simp only [he]

private lemma coset (A : Patterns n m) (y : Bits m) :
    fiber A y = 0 ∨ fiber A y = fiber A 0 := by
  by_cases h : ∃ z, syndrome A z = y
  · right
    obtain ⟨z,rfl⟩ := h
    symm
    apply Fintype.sum_equiv (Equiv.addRight z)
    intro x
    have hs : syndrome A (x+z) = syndrome A x + syndrome A z := by
      funext j
      simp [syndrome, add_mul, sum_add_distrib]
    simp [hs]
  · left
    exact sum_eq_zero fun x _ => if_neg (fun e => h ⟨x,e⟩)

private lemma total (A : Patterns n m) : (∑ y, fiber A y) = 2^n := by
  unfold fiber
  rw [sum_comm]
  simp [Bits, ZMod.card]

private lemma extend (A : Patterns n m) (c : Bits m) :
    fiber (Fin.cons c A : Patterns (n+1) m) 0 = fiber A 0 + fiber A (-c) := by
  unfold fiber
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ZMod 2)).sum_comp, Fintype.sum_prod_type]
  have sx (b : ZMod 2) (x : Bits n) :
      syndrome (Fin.cons c A : Patterns (n+1) m) (Fin.cons b x) =
        (fun j => b * c j) + syndrome A x := by
    funext j
    simp [syndrome,Fin.sum_univ_succ]
  have two (f : ZMod 2 → ℕ) : (∑ b, f b) = f 0 + f 1 := by
    exact Fin.sum_univ_two f
  rw [two]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,sx,zero_mul,one_mul]
  change (∑ x, if (0 : Bits m) + syndrome A x = 0 then 1 else 0) +
    (∑ x, if c + syndrome A x = 0 then 1 else 0) = _
  simp only [zero_add, add_eq_zero_iff_neg_eq, eq_comm (a := -c)]

private lemma lower (A : Patterns n m) :
    max (2^m) (2^n) ≤ 2^m * fiber A 0 := by
  apply max_le
  · have hp : 1 ≤ fiber A 0 := by
      have h0 : syndrome A 0 = 0 := by funext j; simp [syndrome]
      unfold fiber
      apply le_trans _ (single_le_sum (f := fun x => if syndrome A x = 0 then 1 else (0:ℕ))
        (fun _ _ => Nat.zero_le _) (mem_univ (0 : Bits n)))
      simp [h0]
    exact Nat.le_mul_of_pos_right _ hp
  · rw [← total A]
    have h : (∑ y, fiber A y) ≤ ∑ _y : Bits m, fiber A 0 := by
      apply sum_le_sum
      intro y _
      rcases coset A y with e|e <;> simp [e]
    simpa [Bits, ZMod.card] using h

private def raw (n m k : ℕ) : ℕ := ∑ A : Patterns n m, (fiber A 0)^k

private lemma moment (A : Patterns n m) (k : ℕ) :
    (∑ c : Bits m, (fiber (Fin.cons c A : Patterns (n+1) m) 0)^(k+1)) =
    2^m * (fiber A 0)^(k+1) + (2^(k+1)-1)*2^n*(fiber A 0)^k := by
  have step (c : Bits m) :
      (fiber (Fin.cons c A : Patterns (n+1) m) 0)^(k+1) =
      (fiber A 0)^(k+1) + (2^(k+1)-1)*(fiber A 0)^k*fiber A (-c) := by
    rw [extend]
    rcases coset A (-c) with e|e
    · simp [e]
    rw [e, ← two_mul, mul_pow]
    have he := Nat.sub_add_cancel (Nat.one_le_pow (k+1) 2 (by decide))
    calc
      _ = ((2^(k+1)-1)+1)*(fiber A 0)^(k+1) := by rw [he]
      _ = _ := by rw [pow_succ (fiber A 0)]; ring
  simp only [step,sum_add_distrib,← mul_sum]
  have neg : (∑ c, fiber A (-c)) = 2^n :=
    (Equiv.sum_comp (Equiv.neg (Bits m)) (fiber A)).trans (total A)
  rw [neg,sum_const,card_univ,nsmul_eq_mul]
  simp only [Bits,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_id]
  ring

private lemma next_raw (n m k : ℕ) : raw (n+1) m (k+1) =
    2^m * raw n m (k+1) + (2^(k+1)-1)*2^n * raw n m k := by
  unfold raw
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bits m)).sum_comp, Fintype.sum_prod_type,
    sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun A _ => moment A k

private def cap (n m k : ℕ) : ℕ := ∏ i ∈ range k, (2^m + 2^n * 2^i)

private lemma cap_inc (n m k : ℕ) : cap n m k ≤ cap (n+1) m k := by
  induction k with
  | zero => simp [cap]
  | succ k ih =>
    unfold cap at *
    rw [prod_range_succ, prod_range_succ]
    exact Nat.mul_le_mul ih (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (by rw [pow_succ]; omega)) _)

private lemma next_cap (n m k : ℕ) :
    cap n m (k+1) + (2^(k+1)-1)*2^n * cap n m k ≤ cap (n+1) m (k+1) := by
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cap_inc n m k)) _) ?_
  have hfirst : cap n m (k+1) = cap (n+1) m k * (2^m + 2^n) := by
    unfold cap
    rw [prod_range_succ']
    simp only [pow_zero,mul_one]
    congr 1
    apply prod_congr rfl
    intro i _
    ring
  rw [hfirst]
  unfold cap
  rw [prod_range_succ (n := k)]
  have he := Nat.sub_add_cancel (Nat.one_le_pow (k+1) 2 (by decide))
  apply le_of_eq
  calc
    _ = (∏ i ∈ range k, (2^m + 2^(n+1) * 2^i)) *
       (2^m + 2^n * ((2^(k+1)-1)+1)) := by ring
    _ = _ := by rw [he]; ring
private lemma bound (n m k : ℕ) : (2^m)^k * raw n m k ≤ (2^m)^n * cap n m k := by
  induction n generalizing k with
  | zero =>
    have one (A : Patterns 0 m) : fiber A 0 = 1 := by
      have hz (x : Bits 0) : syndrome A x = 0 := by funext j; simp [syndrome]
      simp [fiber,hz,Bits]
    have base : raw 0 m k = 1 := by
      unfold raw
      simp only [one,one_pow,sum_const,card_univ]
      simp [Patterns]
    rw [base,mul_one,pow_zero,one_mul]
    clear base
    induction k with
    | zero => simp [cap]
    | succ k ih =>
      unfold cap at *
      rw [pow_succ (2^m),prod_range_succ]
      exact Nat.mul_le_mul ih (Nat.le_add_right _ _)
  | succ n ih =>
    cases k with
    | zero => simp [raw,Patterns,Bits,ZMod.card,cap]
    | succ k =>
      rw [next_raw]
      calc
        _ = 2^m * ((2^m)^(k+1) * raw n m (k+1) +
              (2^(k+1)-1)*2^n * ((2^m)^k * raw n m k)) := by ring
        _ ≤ 2^m * ((2^m)^n * cap n m (k+1) +
              (2^(k+1)-1)*2^n * ((2^m)^n * cap n m k)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (ih (k+1)) (Nat.mul_le_mul_left _ (ih k)))
        _ = (2^m)^(n+1) * (cap n m (k+1) + (2^(k+1)-1)*2^n * cap n m k) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (next_cap n m k)

end KummerSample

open KummerSample in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_31649_c2.main := by
  intro n m q p _ hq hp
  constructor
  · intro A
    rw [identify hq (hp A)]
    exact lower A
  · intro k
    simp only [fun A => identify hq (hp A), mul_pow, ← mul_sum]
    exact bound n m k
