import OMAStatements.S_oeis_a126360_c2
import Mathlib

/-
Route. A generic count of words whose consecutive letters are related (ChainCount): the number
of such words of length n + 1 starting at s obeys the transfer recursion, which is the former
edition's matrix power applied to the vector of ones. The former edition's proof of the
recurrence and g.f. (copied, credited) then transfers to the count.
-/

namespace ChainCount

variable {S : Type} [Fintype S] [DecidableEq S] (R : S → S → Prop) [DecidableRel R]

/-- consecutive entries are related -/
def Chain {n : ℕ} (w : Fin n → S) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → R (w i) (w j)

instance {n : ℕ} (w : Fin n → S) : Decidable (Chain R w) := by
  unfold Chain; infer_instance

theorem chain_cons {n : ℕ} (x : S) (v : Fin (n + 1) → S) :
    Chain R (Fin.cons x v : Fin (n + 2) → S) ↔ R x (v 0) ∧ Chain R v := by
  constructor
  · intro h
    refine ⟨?_, fun i j hij => ?_⟩
    · have := h 0 1 rfl
      simpa using this
    · have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨h0, h⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      have hj : j = 1 := Fin.ext (by simp at hij; simp [hij])
      subst hj
      simpa using h0
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ]
        exact h i j (by simp at hij; omega)

/-- number of chains of length `n + 1` starting at `s` -/
def f (n : ℕ) (s : S) : ℤ :=
  ∑ v : Fin (n + 1) → S, if v 0 = s ∧ Chain R v then 1 else 0

theorem f_zero (s : S) : f R 0 s = 1 := by
  unfold f
  have hc : ∀ v : Fin 1 → S, Chain R v := fun v i j hij => by omega
  simp only [hc, and_true]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ (fun x => if x = s then (1 : ℤ) else 0)
    (fun v => by simp [Equiv.funUnique])]
  simp

theorem f_succ (n : ℕ) (s : S) :
    f R (n + 1) s = ∑ t, (if R s t then 1 else 0) * f R n t := by
  unfold f
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => S) (fun p => if (Fin.cons p.1 p.2 : Fin (n+2) → S) 0 = s
      ∧ Chain R (Fin.cons p.1 p.2 : Fin (n+2) → S) then (1:ℤ) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.cons_zero, chain_cons]
  have hL : (∑ x, ∑ v : Fin (n+1) → S, if x = s ∧ R x (v 0) ∧ Chain R v then (1:ℤ) else 0)
      = ∑ v : Fin (n+1) → S, if R s (v 0) ∧ Chain R v then 1 else 0 := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hL]
  have hR : ∀ t, (if R s t then (1:ℤ) else 0) * (∑ v : Fin (n+1) → S, if v 0 = t ∧ Chain R v then 1 else 0)
      = ∑ v : Fin (n+1) → S, (if R s t then 1 else 0) * (if v 0 = t ∧ Chain R v then 1 else 0) :=
    fun t => Finset.mul_sum _ _ _
  simp only [hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (v 0)]
  · by_cases h1 : R s (v 0) <;> by_cases h2 : Chain R v <;> simp [h1, h2]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- all chains of length `n + 1` -/
theorem total (n : ℕ) :
    (∑ v : Fin (n + 1) → S, if Chain R v then (1 : ℤ) else 0) = ∑ s, f R n s := by
  unfold f
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (v 0)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem card_eq_sum {n : ℕ} :
    (Nat.card {v : Fin n → S // Chain R v} : ℤ) = ∑ v : Fin n → S, if Chain R v then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  rw [Finset.card_filter]
  push_cast
  rfl

end ChainCount

/-! The former edition's definitions and proof, copied word for word (statement by @Heart-galaxy,
merged proof proofs/oeis-a126360.lean), in their own namespace. -/
namespace A126360P

open Finset Matrix PowerSeries

def adjacency : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => if i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 then 1 else 0

def ones : Fin 6 → ℤ := fun _ => 1

def a : ℕ → ℤ
  | 0 => 1
  | n + 1 => ∑ i : Fin 6, (adjacency ^ n *ᵥ ones) i

noncomputable def generating : PowerSeries ℤ := PowerSeries.mk a

noncomputable def denominator : PowerSeries ℤ := X ^ 3 + C 3 * X ^ 2 - C 4 * X + 1

noncomputable def numerator : PowerSeries ℤ := -X ^ 3 - C 5 * X ^ 2 + C 2 * X + 1

theorem former :
    (∀ n : ℕ, 3 < n → a n = 4 * a (n - 1) - 3 * a (n - 2) - a (n - 3)) ∧
      denominator * generating = numerator := by
  have c : adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ ones)) =
      (4:ℤ) • (adjacency *ᵥ (adjacency *ᵥ ones)) - (3:ℤ) • (adjacency *ᵥ ones) - ones := by decide
  have R (m : ℕ) : a (m+4) = 4 * a (m+3) - 3 * a (m+2) - a (m+1) := by
    simp only [a, pow_succ, ← mulVec_mulVec, c, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sum_sub_distrib, ← mul_sum]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact R k
  · ext (_ | _ | _ | _ | m) <;>
      simp only [denominator, numerator, generating, add_mul, sub_mul, mul_assoc,
        map_add, map_sub, map_neg, coeff_C_mul] <;>
      simp (disch := omega) [coeff_X_pow_mul', coeff_succ_X_mul, coeff_X, coeff_X_pow,
        coeff_one, Nat.reduceSubDiff] <;> try decide
    linarith [R m]

end A126360P

/-! The count of digit strings equals the former edition's matrix formula. -/
namespace A126360L

open Finset Matrix ChainCount

/-- Adjacent digits differ by one or less. -/
def Near (x y : Fin 6) : Prop := x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1

instance : DecidableRel Near := fun x y => by unfold Near; infer_instance

theorem mulVec_eq (n : ℕ) (s : Fin 6) :
    (A126360P.adjacency ^ n *ᵥ A126360P.ones) s = f Near n s := by
  induction n generalizing s with
  | zero => simp [f_zero, A126360P.ones]
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, f_succ]
    rw [show A126360P.adjacency ^ n *ᵥ A126360P.ones = f Near n from funext ih]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : s.val ≤ t.val + 1 ∧ t.val ≤ s.val + 1 <;> simp [A126360P.adjacency, Near, h]

theorem a_eq (n : ℕ) : (OMA.S_oeis_a126360_c2.a n : ℤ) = A126360P.a n := by
  have h := card_eq_sum Near (n := n)
  unfold OMA.S_oeis_a126360_c2.a
  rw [show (Nat.card {w : Fin n → Fin 6 // ∀ i j : Fin n, j.val = i.val + 1 →
      (w i).val ≤ (w j).val + 1 ∧ (w j).val ≤ (w i).val + 1}) =
      Nat.card {v : Fin n → Fin 6 // Chain Near v} from rfl, h]
  cases n with
  | zero => simp [A126360P.a, Chain]
  | succ m =>
    rw [total]
    simp only [A126360P.a, mulVec_eq]

end A126360L

theorem OMA.solution : type_of% @OMA.S_oeis_a126360_c2.main := by
  have h : (fun n => (OMA.S_oeis_a126360_c2.a n : ℤ)) = A126360P.a := funext A126360L.a_eq
  obtain ⟨h1, h2⟩ := A126360P.former
  refine ⟨fun n hn => ?_, ?_⟩
  · simp only [A126360L.a_eq]
    exact h1 n hn
  · unfold OMA.S_oeis_a126360_c2.generating
    rw [h]
    exact h2
