import OMAStatements.S_oeis_a183635_c2
import Mathlib

/-! Proof of oeis-a183635-c2. Part (i): the proof on upstream main (PR #53385, shortened by
@science-prince from the proof of @colorcatalyst, first proof by @physbuzz), copied with renamed
namespaces. Part (ii) is new and uses none of the copied lemmas. Flipping the entries off the
checkerboard (m to p - m) turns the 2 X 2 condition into additivity, so the flipped array is
u i + w j; normalised by requiring some u i to be 0, this is a bijection onto the pairs with
u i + w j at most p. Counting the pairs by the largest entry of u, then an Abel summation and a
reindexing of the sums give the conjectured expression. -/

-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted under Apache-2.0. See LICENSE and NOTICE in open-math-agents.

namespace A183635C2.Parent

open OMA.S_oeis_a183635_c2 Finset PowerSeries
open scoped Classical

abbrev Row := Fin 3 → Fin 4

def adj (r s : Row) := ∀ j : Fin 2,
  (r j.castSucc : ℕ) + r j.succ + s j.castSucc + s j.succ = 6

instance (r s : Row) : Decidable (adj r s) := by unfold adj; infer_instance

def d (r : Row) := #{s | adj r s}

-- Split off the top row, keeping the original list predicate.
lemma split_rows (n : ℕ) (p : List Row → Prop) :
    (∑ v : List.Vector Row (n + 1), if p v.val then 1 else 0 : ℕ) =
      ∑ r : Row, ∑ v : List.Vector Row n, if p (r :: v.val) then 1 else 0 := by
  let e : Row × List.Vector Row n ≃ List.Vector Row (n + 1) :=
    ⟨fun x => List.Vector.cons x.1 x.2, fun v => (v.head, v.tail),
     by intro x; simp, by intro v; simp⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp [e]

-- Every neighbor has the same degree, so each extra row multiplies the count by d r.
set_option maxHeartbeats 8000000 in
lemma extensions (n : ℕ) (r : Row) :
    (∑ v : List.Vector Row n, if IsSolution (r :: v.val) then 1 else 0) = d r ^ n := by
  induction n generalizing r with
  | zero =>
    rw [Fintype.sum_subsingleton _ List.Vector.nil]
    simp [List.Vector.nil, IsSolution]
  | succ n ih =>
    have h : ∀ r s, adj r s → d s = d r := by decide +kernel
    have pair (s : Row) (l : List Row) :
        IsSolution (r :: s :: l) ↔ adj r s ∧ IsSolution (s :: l) := List.isChain_cons_cons
    rw [split_rows n (fun l => IsSolution (r :: l))]
    simp only [pair, ite_and, sum_ite_irrel, sum_const_zero, ih]
    rw [← sum_filter, sum_congr rfl fun s hs => by rw [h r s (mem_filter.mp hs).2],
      sum_const, smul_eq_mul, pow_succ']
    rfl

set_option maxHeartbeats 4000000 in
lemma count_rows (n : ℕ) : a n = 18 + 24 * 2 ^ n + 18 * 3 ^ n + 4 * 4 ^ n := by
  rw [a, ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun l : List Row => l.length = n + 1) IsSolution)]
  change Nat.card {v : List.Vector Row (n + 1) // IsSolution v.val} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, split_rows n IsSolution]
  have hd : ∀ t ∈ univ, d t ∈ ({1,2,3,4} : Finset ℕ) := by decide +kernel
  have hc : ∀ j ∈ ({1,2,3,4} : Finset ℕ), #{t | d t = j} =
      if j = 4 then 4 else 6*j*(4-j) := by decide +kernel
  simp_rw [extensions]
  rw [← sum_fiberwise_of_maps_to' hd (· ^ n)]
  simp (disch := decide) [hc, smul_eq_mul]
  ring

theorem parent_part :
    (∀ n > 4, (a n : ℤ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)) ∧
    (PowerSeries.mk (fun n => (a (n + 1) : ℚ)) *
        ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X)) =
      4 * (34 - 255 * X + 578 * X ^ 2 - 384 * X ^ 3)) ∧
    (∀ n ≥ 1, (a n : ℚ) = 18 + 3 * 2 ^ (3 + n) + 2 * 3 ^ (2 + n) + 4 ^ (1 + n)) := by
  refine ⟨fun n hn => ?_, ?_, fun n _ => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp [count_rows]
    ring
  · ring_nf
    ext n
    simp only [← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_mul_C,
      coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_mk]
    rcases n with _ | _ | _ | _ | j <;> simp [count_rows, coeff_succ_mul_X] <;> ring
  · simp [count_rows]
    ring

end A183635C2.Parent

namespace A183635C2
open Finset OMA.S_oeis_a183635_c2

/-- `P q = ∑_{b < q} (b+1)^C (q-b)^R`. -/
def P (R C q : ℕ) : ℤ := ∑ b ∈ range q, ((b : ℤ) + 1) ^ C * ((q : ℤ) - b) ^ R

lemma icc_eq_P (R C q : ℕ) :
    ∑ i ∈ Icc 1 q, (i : ℤ) ^ R * ((q : ℤ) + 1 - i) ^ C = P R C q := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel, P,
    ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [show ((1 + (q - 1 - j) : ℕ) : ℤ) = (q : ℤ) - j by omega]
  ring

lemma H_eq (R C c : ℕ) (hR : 0 < R) (hC : 0 < C) :
    ∑ b ∈ range (c + 1), (((b : ℤ) + 1) ^ C - (b : ℤ) ^ C) *
        (((c : ℤ) - b + 1) ^ R - ((c : ℤ) - b) ^ R) =
      P R C (c + 1) - 2 * P R C c + (if c = 0 then 0 else P R C (c - 1)) := by
  have z1 : (0 : ℤ) ^ R = 0 := zero_pow (by omega)
  have z2 : (0 : ℤ) ^ C = 0 := zero_pow (by omega)
  have A1 : ∑ b ∈ range (c + 1), ((b : ℤ) + 1) ^ C * ((c : ℤ) - b + 1) ^ R = P R C (c + 1) := by
    unfold P; refine sum_congr rfl fun b _ => ?_; push_cast; ring
  have A2 : ∑ b ∈ range (c + 1), ((b : ℤ) + 1) ^ C * ((c : ℤ) - b) ^ R = P R C c := by
    rw [sum_range_succ, sub_self, z1, mul_zero, add_zero]; rfl
  have A3 : ∑ b ∈ range (c + 1), (b : ℤ) ^ C * ((c : ℤ) - b + 1) ^ R = P R C c := by
    rw [sum_range_succ']; simp only [Nat.cast_zero, z2, zero_mul, add_zero]
    unfold P; refine sum_congr rfl fun b _ => ?_; push_cast; ring
  have A4 : ∑ b ∈ range (c + 1), (b : ℤ) ^ C * ((c : ℤ) - b) ^ R =
      (if c = 0 then 0 else P R C (c - 1)) := by
    rw [sum_range_succ']; simp only [Nat.cast_zero, z2, zero_mul, add_zero]
    rcases c with _ | c
    · simp
    · rw [if_neg (by omega), Nat.add_sub_cancel, sum_range_succ]
      push_cast
      rw [show ((c : ℤ) + 1 - (c + 1)) = 0 by ring, z1, mul_zero, add_zero]
      unfold P; refine sum_congr rfl fun b _ => ?_; ring
  have : ∀ b : ℕ, (((b : ℤ) + 1) ^ C - (b : ℤ) ^ C) *
        (((c : ℤ) - b + 1) ^ R - ((c : ℤ) - b) ^ R) =
      ((b : ℤ) + 1) ^ C * ((c : ℤ) - b + 1) ^ R - ((b : ℤ) + 1) ^ C * ((c : ℤ) - b) ^ R
      - (b : ℤ) ^ C * ((c : ℤ) - b + 1) ^ R + (b : ℤ) ^ C * ((c : ℤ) - b) ^ R := fun b => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, A1, A2, A3, A4]
  ring

lemma formula_eq (n k p : ℕ) :
    (∑ i ∈ Finset.Icc 1 (p + 1), (i : ℤ) ^ (n + 1) * ((p : ℤ) + 2 - i) ^ (k + 1)) -
        2 * (∑ i ∈ Finset.Icc 1 p, (i : ℤ) ^ (n + 1) * ((p : ℤ) + 1 - i) ^ (k + 1)) +
        (∑ i ∈ Finset.Icc 1 (p - 1), (i : ℤ) ^ (n + 1) * ((p : ℤ) - i) ^ (k + 1)) =
    ∑ b ∈ range (p + 1), (((b : ℤ) + 1) ^ (k + 1) - (b : ℤ) ^ (k + 1)) *
        (((p : ℤ) - b + 1) ^ (n + 1) - ((p : ℤ) - b) ^ (n + 1)) := by
  rw [H_eq _ _ _ (by omega) (by omega)]
  have e1 := icc_eq_P (n + 1) (k + 1) (p + 1)
  have e2 := icc_eq_P (n + 1) (k + 1) p
  push_cast at e1
  rw [show ((p : ℤ) + 1 + 1) = p + 2 by ring] at e1
  rw [e1, e2]
  rcases p with _ | p
  · simp
  · have e3 := icc_eq_P (n + 1) (k + 1) p
    rw [if_neg (by omega), Nat.add_sub_cancel, ← e3]
    push_cast
    congr 1


lemma additive_of_local {n k : ℕ} (f : Fin (n + 1) → Fin (k + 1) → ℤ)
    (h : ∀ (i : Fin n) (j : Fin k), f i.castSucc j.castSucc + f i.succ j.succ =
      f i.succ j.castSucc + f i.castSucc j.succ) :
    ∀ i j, f i j + f 0 0 = f i 0 + f 0 j := by
  have hrow : ∀ (i : Fin n) (j : Fin (k + 1)),
      f i.succ j - f i.castSucc j = f i.succ 0 - f i.castSucc 0 := by
    intro i j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => have := h i j; linarith
  intro i j
  induction i using Fin.induction with
  | zero => ring
  | succ i ih => have := hrow i j; linarith

/-- The checkerboard flip of an array. -/
def flip {n k p : ℕ} (M : Fin (n + 1) → Fin (k + 1) → Fin (p + 1)) (i : Fin (n + 1))
    (j : Fin (k + 1)) : ℕ :=
  if (i.val + j.val) % 2 = 0 then M i j else p - M i j

lemma flip_le {n k p : ℕ} (M : Fin (n + 1) → Fin (k + 1) → Fin (p + 1)) (i j) :
    flip M i j ≤ p := by
  have := (M i j).isLt; unfold flip; split_ifs <;> omega

lemma flip_additive {n k p : ℕ} (M : Fin (n + 1) → Fin (k + 1) → Fin (p + 1))
    (hM : Block n k p M) : ∀ i i' j j', flip M i j + flip M i' j' = flip M i j' + flip M i' j := by
  have hl := additive_of_local (fun i j => (flip M i j : ℤ)) (by
    intro i j
    have := hM i j
    have b1 := (M i.castSucc j.castSucc).isLt
    have b2 := (M i.castSucc j.succ).isLt
    have b3 := (M i.succ j.castSucc).isLt
    have b4 := (M i.succ j.succ).isLt
    simp only [flip, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega)
  intro i i' j j'
  have h1 := hl i j; have h2 := hl i' j'; have h3 := hl i j'; have h4 := hl i' j
  omega

/-- Pairs `(u, w)` with `u` vanishing somewhere and `u i + w j ≤ p`. -/
abbrev Pairs (n k p : ℕ) : Type :=
  {q : (Fin (n + 1) → Fin (p + 1)) × (Fin (k + 1) → Fin (p + 1)) //
    (∃ i, q.1 i = 0) ∧ ∀ i j, (q.1 i : ℕ) + q.2 j ≤ p}

def phi {n k p : ℕ} (q : Pairs n k p) : {M : Fin (n + 1) → Fin (k + 1) → Fin (p + 1) // Block n k p M} :=
  ⟨fun i j => ⟨if (i.val + j.val) % 2 = 0 then (q.1.1 i : ℕ) + q.1.2 j
      else p - ((q.1.1 i : ℕ) + q.1.2 j), by have := q.2.2 i j; split_ifs <;> omega⟩, by
    intro i j
    have h1 := q.2.2 i.castSucc j.castSucc
    have h2 := q.2.2 i.castSucc j.succ
    have h3 := q.2.2 i.succ j.castSucc
    have h4 := q.2.2 i.succ j.succ
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega⟩

lemma phi_val {n k p : ℕ} (q : Pairs n k p) (i j) :
    flip (phi q).1 i j = (q.1.1 i : ℕ) + q.1.2 j := by
  have := q.2.2 i j
  simp only [flip, phi]
  split_ifs <;> omega

lemma phi_bij (n k p : ℕ) : Function.Bijective (@phi n k p) := by
  constructor
  · intro q q' he
    have hv : ∀ i j, (q.1.1 i : ℕ) + q.1.2 j = q'.1.1 i + q'.1.2 j := fun i j => by
      rw [← phi_val q, ← phi_val q', he]
    obtain ⟨i0, hi0⟩ := q.2.1
    obtain ⟨i1, hi1⟩ := q'.2.1
    have hi0' : (q.1.1 i0 : ℕ) = 0 := by rw [hi0]; rfl
    have hi1' : (q'.1.1 i1 : ℕ) = 0 := by rw [hi1]; rfl
    have hw : ∀ j, q.1.2 j = q'.1.2 j := by
      intro j
      have a1 := hv i0 j; have a2 := hv i1 j
      exact Fin.ext (by omega)
    have hu : ∀ i, q.1.1 i = q'.1.1 i := by
      intro i
      have a1 := hv i 0
      have := congrArg Fin.val (hw 0)
      exact Fin.ext (by omega)
    exact Subtype.ext (Prod.ext (funext hu) (funext hw))
  · rintro ⟨M, hM⟩
    have hadd := flip_additive M hM
    obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image univ (fun i => flip M i 0) univ_nonempty
    have hmin' : ∀ i, flip M i0 0 ≤ flip M i 0 := fun i => hmin i (mem_univ _)
    have hle := flip_le M
    refine ⟨⟨⟨fun i => ⟨flip M i 0 - flip M i0 0, by have := hle i 0; omega⟩,
      fun j => ⟨flip M i0 j, by have := hle i0 j; omega⟩⟩, ⟨i0, by ext; simp⟩, ?_⟩, ?_⟩
    · intro i j
      have := hadd i i0 j 0; have := hmin' i; have := hle i j
      simp only
      omega
    · apply Subtype.ext
      funext i j
      apply Fin.ext
      have h1 := hadd i i0 j 0; have := hmin' i; have := hle i j
      have hb := (M i j).isLt
      simp only [phi]
      unfold flip at *
      split_ifs at * <;> omega


lemma fin_card_filter (p : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #(univ.filter (fun m : Fin (p + 1) => P m)) = #((range (p + 1)).filter P) := by
  rw [card_filter, card_filter, Fin.sum_univ_eq_sum_range (fun m => if P m then 1 else 0)]

lemma card_pi_le (k p c : ℕ) (hc : c ≤ p) :
    #(univ.filter (fun w : Fin (k + 1) → Fin (p + 1) => ∀ j, (w j : ℕ) ≤ c)) = (c + 1) ^ (k + 1) := by
  have : univ.filter (fun w : Fin (k + 1) → Fin (p + 1) => ∀ j, (w j : ℕ) ≤ c) =
      Fintype.piFinset (fun _ => univ.filter (fun m : Fin (p + 1) => (m : ℕ) ≤ c)) := by
    ext w; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    fin_card_filter p (· ≤ c)]
  congr 1
  rw [show (range (p + 1)).filter (· ≤ c) = range (c + 1) by ext; simp; omega, card_range]

lemma card_pi_pos_le (k p c : ℕ) (hc : c ≤ p) :
    #(univ.filter (fun w : Fin (k + 1) → Fin (p + 1) => ∀ j, 1 ≤ (w j : ℕ) ∧ (w j : ℕ) ≤ c)) =
      c ^ (k + 1) := by
  have : univ.filter (fun w : Fin (k + 1) → Fin (p + 1) => ∀ j, 1 ≤ (w j : ℕ) ∧ (w j : ℕ) ≤ c) =
      Fintype.piFinset (fun _ => univ.filter (fun m : Fin (p + 1) => 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ c)) := by
    ext w; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    fin_card_filter p (fun m => 1 ≤ m ∧ m ≤ c)]
  congr 1
  rw [show (range (p + 1)).filter (fun m => 1 ≤ m ∧ m ≤ c) = Icc 1 c by ext; simp; omega,
    Nat.card_Icc, Nat.add_sub_cancel]

lemma card_zero_le (n p c : ℕ) (hc : c ≤ p) :
    (#(univ.filter (fun u : Fin (n + 1) → Fin (p + 1) =>
      (∃ i, u i = 0) ∧ ∀ i, (u i : ℕ) ≤ c)) : ℤ) = ((c : ℤ) + 1) ^ (n + 1) - (c : ℤ) ^ (n + 1) := by
  have h := card_filter_add_card_filter_not
    (s := univ.filter (fun u : Fin (n + 1) → Fin (p + 1) => ∀ i, (u i : ℕ) ≤ c))
    (fun u => ∃ i, u i = 0)
  rw [filter_filter, filter_filter, card_pi_le n p c hc] at h
  have e1 : univ.filter (fun u : Fin (n + 1) → Fin (p + 1) => (∀ i, (u i : ℕ) ≤ c) ∧ ∃ i, u i = 0) =
      univ.filter (fun u => (∃ i, u i = 0) ∧ ∀ i, (u i : ℕ) ≤ c) := by
    ext u; simp only [mem_filter, mem_univ, true_and]; tauto
  have e2 : univ.filter (fun u : Fin (n + 1) → Fin (p + 1) => (∀ i, (u i : ℕ) ≤ c) ∧ ¬ ∃ i, u i = 0) =
      univ.filter (fun u => ∀ i, 1 ≤ (u i : ℕ) ∧ (u i : ℕ) ≤ c) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, not_exists, Fin.ext_iff, Fin.val_zero]
    constructor
    · rintro ⟨h1, h2⟩ i; have := h1 i; have := h2 i; omega
    · intro h; exact ⟨fun i => (h i).2, fun i => by have := h i; omega⟩
  rw [e1, e2, card_pi_pos_le n p c hc] at h
  have h' := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at h'
  linarith

/-- The largest entry of `u`. -/
def top {n p : ℕ} (u : Fin (n + 1) → Fin (p + 1)) : ℕ := univ.sup (fun i => (u i : ℕ))

lemma top_le {n p : ℕ} (u : Fin (n + 1) → Fin (p + 1)) : top u ≤ p :=
  Finset.sup_le fun i _ => Nat.lt_succ_iff.mp (u i).isLt

lemma top_add_le_iff {n p : ℕ} (u : Fin (n + 1) → Fin (p + 1)) (b : ℕ) (hb : b ≤ p) :
    top u + b ≤ p ↔ ∀ i, (u i : ℕ) ≤ p - b := by
  rw [show top u + b ≤ p ↔ top u ≤ p - b by omega, top, Finset.sup_le_iff]
  simp

lemma card_w (k p : ℕ) {n : ℕ} (u : Fin (n + 1) → Fin (p + 1)) :
    #(univ.filter (fun w : Fin (k + 1) → Fin (p + 1) => ∀ i j, (u i : ℕ) + w j ≤ p)) =
      (p - top u + 1) ^ (k + 1) := by
  rw [← card_pi_le k p (p - top u) (by omega)]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h j
    have := (top_add_le_iff u (w j) (by have := (w j).isLt; omega)).mpr (fun i => by
      have := h i j; omega)
    omega
  · intro h i j
    have := h j
    have : (u i : ℕ) ≤ top u := Finset.le_sup (f := fun i => (u i : ℕ)) (mem_univ i)
    have := top_le u
    omega

lemma telescope (p t C : ℕ) (ht : t ≤ p) (hC : 0 < C) :
    (((p - t + 1 : ℕ)) : ℤ) ^ C =
      ∑ b ∈ range (p + 1), if t + b ≤ p then ((b : ℤ) + 1) ^ C - (b : ℤ) ^ C else 0 := by
  rw [← sum_filter, show (range (p + 1)).filter (fun b => t + b ≤ p) = range (p - t + 1) by
    ext; simp; omega]
  have := sum_range_sub (fun b : ℕ => (b : ℤ) ^ C) (p - t + 1)
  push_cast at this
  rw [this]
  simp [zero_pow hC.ne']

lemma card_pairs (n k p : ℕ) :
    (Nat.card (Pairs n k p) : ℤ) =
      ∑ b ∈ range (p + 1), (((b : ℤ) + 1) ^ (k + 1) - (b : ℤ) ^ (k + 1)) *
        (((p : ℤ) - b + 1) ^ (n + 1) - ((p : ℤ) - b) ^ (n + 1)) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  have step : ∀ u : Fin (n + 1) → Fin (p + 1),
      ((∑ w : Fin (k + 1) → Fin (p + 1),
        if (∃ i, (u, w).1 i = 0) ∧ ∀ i j, ((u, w).1 i : ℕ) + (u, w).2 j ≤ p then 1 else 0 : ℕ) : ℤ) =
      ∑ b ∈ range (p + 1), if (∃ i, u i = 0) ∧ top u + b ≤ p then
        ((b : ℤ) + 1) ^ (k + 1) - (b : ℤ) ^ (k + 1) else 0 := by
    intro u
    by_cases hz : ∃ i, u i = 0
    · simp only [hz, true_and]
      rw [← card_filter, card_w k p u, Nat.cast_pow, telescope p (top u) (k + 1) (top_le u) (by omega)]
    · simp [hz]
  rw [Nat.cast_sum]
  simp only [step]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have hb := Nat.lt_succ_iff.mp (mem_range.mp hb)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  rw [show ((p : ℤ) - b) = ((p - b : ℕ) : ℤ) by push_cast [hb]; ring,
    ← card_zero_le n p (p - b) (by omega)]
  congr 2
  ext u
  simp only [mem_filter, mem_univ, true_and, top_add_le_iff u b hb]


theorem count_part (n k p : ℕ) :
    (Nat.card {M : Fin (n + 1) → Fin (k + 1) → Fin (p + 1) // Block n k p M} : ℤ) =
      (∑ i ∈ Finset.Icc 1 (p + 1), (i : ℤ) ^ (n + 1) * ((p : ℤ) + 2 - i) ^ (k + 1)) -
        2 * (∑ i ∈ Finset.Icc 1 p, (i : ℤ) ^ (n + 1) * ((p : ℤ) + 1 - i) ^ (k + 1)) +
        (∑ i ∈ Finset.Icc 1 (p - 1), (i : ℤ) ^ (n + 1) * ((p : ℤ) - i) ^ (k + 1)) := by
  rw [formula_eq, ← card_pairs, Nat.card_eq_of_bijective _ (phi_bij n k p)]

end A183635C2

theorem OMA.solution : type_of% @OMA.S_oeis_a183635_c2.main :=
  ⟨A183635C2.Parent.parent_part, A183635C2.count_part⟩
