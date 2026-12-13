import OMAStatements.S_mo_239965
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic

open OMA.S_mo_239965 Finset

namespace W18K

section gen
variable {B : Type*} [CommRing B]

def QQ (cc : ℕ → B) (y : B) (m : ℕ) : B := ∑ j ∈ range (m+1), cc (m - j) * y ^ j

theorem QQ_zero (cc : ℕ → B) (y : B) : QQ cc y 0 = cc 0 := by simp [QQ]

theorem QQ_succ (cc : ℕ → B) (y : B) (m : ℕ) : QQ cc y (m+1) = y * QQ cc y m + cc (m+1) := by
  unfold QQ
  rw [sum_range_succ' _ (m+1), mul_sum]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [show m + 1 - (j+1) = m - j by omega, pow_succ]; ring
  · simp

def SS (cc : ℕ → B) (x y : B) (n : ℕ) : B := ∑ i ∈ range n, x ^ i * QQ cc y (n - 1 - i)

theorem SS_succ (cc : ℕ → B) (x y : B) (n : ℕ) :
    SS cc x y (n+1) = QQ cc y n + x * SS cc x y n := by
  unfold SS
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    rw [show n + 1 - 1 - (i+1) = n - 1 - i by omega, pow_succ]; ring

theorem SS_tele (cc : ℕ → B) (x y : B) (n : ℕ) :
    (x - y) * SS cc x y n = QQ cc x n - QQ cc y n := by
  induction n with
  | zero => simp [SS, QQ]
  | succ n ih =>
    rw [SS_succ, QQ_succ, QQ_succ]
    linear_combination x * ih

def DD (cc : ℕ → B) (x : B) (n : ℕ) : B :=
  ∑ k ∈ range n, ((n - k : ℕ) : B) * cc k * x ^ (n - 1 - k)

theorem QQ_refl (cc : ℕ → B) (x : B) (n : ℕ) :
    QQ cc x n = ∑ k ∈ range (n+1), cc k * x ^ (n - k) := by
  unfold QQ
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show n - (n + 1 - 1 - k) = k by omega, show n + 1 - 1 - k = n - k by omega]

theorem DD_succ (cc : ℕ → B) (x : B) (n : ℕ) : DD cc x (n+1) = QQ cc x n + x * DD cc x n := by
  rw [QQ_refl]
  unfold DD
  have h1 : x * ∑ k ∈ range n, ((n - k : ℕ) : B) * cc k * x ^ (n - 1 - k)
      = ∑ k ∈ range (n+1), ((n - k : ℕ) : B) * cc k * x ^ (n - k) := by
    rw [sum_range_succ, mul_sum]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have : x ^ (n - k) = x * x ^ (n - 1 - k) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; ring
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, show n + 1 - k = (n - k) + 1 by omega]
  push_cast
  ring

theorem SS_diag (cc : ℕ → B) (x : B) (n : ℕ) : SS cc x x n = DD cc x n := by
  induction n with
  | zero => simp [SS, DD]
  | succ n ih => rw [SS_succ, DD_succ, ih]

end gen

theorem finSum_eq {R : Type} [CommRing R] : ∀ {n : ℕ} (f : Fin n → R), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n+1, f => by rw [finSum, finSum_eq, Fin.sum_univ_castSucc]

section bridge
variable {R : Type} [CommRing R]

def ccR {r : ℕ} (c : Fin (r+1) → R) (k : ℕ) : R := if hk : k ≤ r then c ⟨k, by omega⟩ else 0

theorem ccR_mk {r : ℕ} (c : Fin (r+1) → R) (k : ℕ) (hk : k < r + 1) : c ⟨k, hk⟩ = ccR c k := by
  rw [ccR, dif_pos (by omega)]

def ah (A : CommRAlg R) : R →+* A.carrier where
  toFun := A.algebraMap
  map_one' := A.map_one
  map_mul' := A.map_mul
  map_zero' := A.map_zero
  map_add' := A.map_add

@[simp] theorem ah_apply (A : CommRAlg R) (a : R) : ah A a = A.algebraMap a := rfl

def rh {A B : CommRAlg R} (φ : RAlgHom A B) : A.carrier →+* B.carrier :=
  RingHom.mk' ⟨⟨φ.toFun, φ.map_one⟩, φ.map_mul⟩ φ.map_add

@[simp] theorem rh_apply {A B : CommRAlg R} (φ : RAlgHom A B) (x : A.carrier) :
    rh φ x = φ.toFun x := rfl

def cA {r : ℕ} (c : Fin (r+1) → R) (A : CommRAlg R) (k : ℕ) : A.carrier := A.algebraMap (ccR c k)

theorem rh_QQ {r : ℕ} (c : Fin (r+1) → R) {A B : CommRAlg R} (φ : RAlgHom A B) (y : A.carrier)
    (m : ℕ) : φ.toFun (QQ (cA c A) y m) = QQ (cA c B) (φ.toFun y) m := by
  change rh φ _ = _
  simp only [QQ, map_sum, map_mul, map_pow, rh_apply, cA, φ.commutes]

theorem rh_SS {r : ℕ} (c : Fin (r+1) → R) {A B : CommRAlg R} (φ : RAlgHom A B) (x y : A.carrier)
    (n : ℕ) : φ.toFun (SS (cA c A) x y n) = SS (cA c B) (φ.toFun x) (φ.toFun y) n := by
  change rh φ _ = _
  simp only [SS, map_sum, map_mul, map_pow, rh_apply, rh_QQ]

theorem evalChernPoly_eq {r : ℕ} (c : Fin (r+1) → R) (B : CommRAlg R) (x : B.carrier) :
    evalChernPoly c B x = QQ (cA c B) x r := by
  rw [evalChernPoly, finSum_eq, QQ, Finset.sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [cA, ccR_mk c]

theorem quot_eq {r : ℕ} (c : Fin (r+1) → R) (A : CommRAlg R) (h : A.carrier) (m : Fin r) :
    quotChernClass c A h m = QQ (cA c A) h m.val := by
  rw [quotChernClass, finSum_eq, QQ, Finset.sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [cA, ccR_mk c]

theorem relDiagCoeff_eq {r : ℕ} (c : Fin (r+1) → R) (i j : Fin r) :
    relDiagCoeff c i j = if i.val + j.val ≤ r - 1 then ccR c (r - 1 - (i.val + j.val)) else 0 := by
  unfold relDiagCoeff
  split_ifs with h
  · rw [ccR_mk c]
  · rfl

theorem relDiag_row {r : ℕ} (c : Fin (r+1) → R) (B : CommRAlg R) (x y : B.carrier) (i : ℕ)
    (hi : i < r) :
    ∑ j : Fin r, B.algebraMap (if i + j.val ≤ r - 1 then ccR c (r - 1 - (i + j.val)) else 0)
        * x ^ i * y ^ j.val
      = x ^ i * QQ (cA c B) y (r - 1 - i) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => B.algebraMap
    (if i + j ≤ r - 1 then ccR c (r - 1 - (i + j)) else 0) * x ^ i * y ^ j) r]
  have hsplit := Finset.sum_range_add (fun j => B.algebraMap
    (if i + j ≤ r - 1 then ccR c (r - 1 - (i + j)) else 0) * x ^ i * y ^ j) (r - 1 - i + 1) i
  rw [show r - 1 - i + 1 + i = r by omega] at hsplit
  rw [hsplit, QQ, mul_sum]
  rw [Finset.sum_eq_zero (s := range i), add_zero]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [if_pos (by omega), cA, show r - 1 - (i + j) = r - 1 - i - j by omega]; ring
  · intro j _
    rw [if_neg (by omega), B.map_zero]; ring

theorem relDiag_eq {r : ℕ} (c : Fin (r+1) → R) (B : CommRAlg R) (x y : B.carrier) :
    relDiagClass c B x y = SS (cA c B) x y r := by
  rw [relDiagClass, finSum_eq, SS, Finset.sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [finSum_eq, ← relDiag_row c B x y i i.isLt]
  refine sum_congr rfl fun j _ => ?_
  rw [relDiagCoeff_eq]

theorem relDiag_symm {r : ℕ} (c : Fin (r+1) → R) (B : CommRAlg R) (x y : B.carrier) :
    relDiagClass c B x y = relDiagClass c B y x := by
  simp only [relDiagClass, finSum_eq]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [relDiagCoeff_eq, Nat.add_comm]
  ring

theorem hom_expand {A B : CommRAlg R} (φ : RAlgHom A B) {n : ℕ} (a : Fin n → R) (h : A.carrier) :
    φ.toFun (finSum (fun i : Fin n => A.algebraMap (a i) * h ^ i.val)) =
      ∑ i : Fin n, B.algebraMap (a i) * (φ.toFun h) ^ i.val := by
  change rh φ _ = _
  rw [finSum_eq, map_sum]
  simp only [map_mul, map_pow, rh_apply, φ.commutes]

theorem hom_expand2 {A B : CommRAlg R} (φ : RAlgHom A B) {n : ℕ} (a : Fin n → Fin n → R)
    (h1 h2 : A.carrier) :
    φ.toFun (finSum (fun i : Fin n => finSum (fun j : Fin n =>
        A.algebraMap (a i j) * h1 ^ i.val * h2 ^ j.val))) =
      ∑ i : Fin n, ∑ j : Fin n, B.algebraMap (a i j) * (φ.toFun h1) ^ i.val
        * (φ.toFun h2) ^ j.val := by
  change rh φ _ = _
  simp only [finSum_eq, map_sum, map_mul, map_pow, rh_apply, φ.commutes]

theorem hom_ext1 {r : ℕ} {A S : CommRAlg R} (h : A.carrier)
    (hspan : ∀ x : A.carrier, ∃ a : Fin r → R,
      x = finSum (fun i : Fin r => A.algebraMap (a i) * h ^ i.val))
    (ψ φ : RAlgHom A S) (he : ψ.toFun h = φ.toFun h) (x : A.carrier) : ψ.toFun x = φ.toFun x := by
  obtain ⟨a, rfl⟩ := hspan x
  rw [hom_expand, hom_expand, he]

theorem hom_ext2 {r : ℕ} {A S : CommRAlg R} (h1 h2 : A.carrier)
    (hspan : ∀ x : A.carrier, ∃ a : Fin r → Fin r → R,
      x = finSum (fun i : Fin r => finSum (fun j : Fin r =>
        A.algebraMap (a i j) * h1 ^ i.val * h2 ^ j.val)))
    (ψ φ : RAlgHom A S) (he1 : ψ.toFun h1 = φ.toFun h1) (he2 : ψ.toFun h2 = φ.toFun h2)
    (x : A.carrier) : ψ.toFun x = φ.toFun x := by
  obtain ⟨a, rfl⟩ := hspan x
  rw [hom_expand2, hom_expand2, he1, he2]

theorem evalChern_map {r : ℕ} (c : Fin (r+1) → R) {A B : CommRAlg R} (φ : RAlgHom A B)
    (x : A.carrier) : φ.toFun (evalChernPoly c A x) = evalChernPoly c B (φ.toFun x) := by
  rw [evalChernPoly_eq, evalChernPoly_eq, rh_QQ]

theorem annih {r : ℕ} {A A2 : CommRAlg R} (h : A.carrier) (h1 h2 : A2.carrier)
    (pr1 pr2 : RAlgHom A A2)
    (hspan : ∀ x : A.carrier, ∃ a : Fin r → R,
      x = finSum (fun i : Fin r => A.algebraMap (a i) * h ^ i.val))
    (e1 : pr1.toFun h = h1) (e2 : pr2.toFun h = h2) (D : A2.carrier) (hD : (h1 - h2) * D = 0)
    (x : A.carrier) : pr1.toFun x * D = pr2.toFun x * D := by
  have h11 : h1 * D = h2 * D := by rw [← sub_eq_zero, ← sub_mul, hD]
  have hpow : ∀ n : ℕ, h1 ^ n * D = h2 ^ n * D := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc h1 ^ (n+1) * D = h1 * (h1 ^ n * D) := by ring
        _ = h1 * (h2 ^ n * D) := by rw [ih]
        _ = h2 ^ n * (h1 * D) := by ring
        _ = h2 ^ n * (h2 * D) := by rw [h11]
        _ = h2 ^ (n+1) * D := by ring
  obtain ⟨a, rfl⟩ := hspan x
  rw [hom_expand, hom_expand, e1, e2, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, hpow, ← mul_assoc]

theorem diag_annih {r : ℕ} (c : Fin (r+1) → R) (A2 : CommRAlg R) (h1 h2 : A2.carrier)
    (e1 : evalChernPoly c A2 h1 = 0) (e2 : evalChernPoly c A2 h2 = 0) :
    (h1 - h2) * relDiagClass c A2 h1 h2 = 0 := by
  rw [relDiag_eq, SS_tele, ← evalChernPoly_eq, ← evalChernPoly_eq, e1, e2, sub_self]

theorem cA_zero {r : ℕ} (hr : 1 ≤ r) (c : Fin (r+1) → R) (hc0 : c ⟨0, by omega⟩ = 1)
    (A : CommRAlg R) : cA c A 0 = 1 := by
  rw [cA, ← ccR_mk c 0 (by omega), hc0, A.map_one]

theorem push2_diag {r : ℕ} (hr : 1 ≤ r) (c : Fin (r+1) → R) (hc0 : c ⟨0, by omega⟩ = 1)
    {A A2 : CommRAlg R} (h : A.carrier) (h1 h2 : A2.carrier) (pr2 : RAlgHom A A2)
    (push2 : A2.carrier → A.carrier)
    (e2 : pr2.toFun h = h2) (Hp2 : IsRelPushforward2 R r A A2 h1 pr2 push2) :
    push2 (relDiagClass c A2 h1 h2) = 1 := by
  let P := AddMonoidHom.mk' push2 Hp2.map_add
  have hP : ∀ z, push2 z = P z := fun z => rfl
  rw [relDiag_eq, SS, hP, map_sum]
  have : ∀ i ∈ range r, P (h1 ^ i * QQ (cA c A2) h2 (r - 1 - i)) =
      QQ (cA c A) h (r - 1 - i) * (if i = r - 1 then 1 else 0) := by
    intro i hi
    rw [mem_range] at hi
    rw [← e2, ← rh_QQ, ← hP, mul_comm (h1 ^ i), Hp2.proj_formula]
    congr 1
    exact Hp2.push_pow ⟨i, hi⟩
  rw [sum_congr rfl this]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range r) (r - 1), if_pos (by simp; omega), Nat.sub_self, QQ_zero,
    cA_zero hr c hc0]

theorem push1_diag {r : ℕ} (hr : 1 ≤ r) (c : Fin (r+1) → R) (hc0 : c ⟨0, by omega⟩ = 1)
    {A A2 : CommRAlg R} (h : A.carrier) (h1 h2 : A2.carrier) (pr1 : RAlgHom A A2)
    (push1 : A2.carrier → A.carrier)
    (e1 : pr1.toFun h = h1) (Hp1 : IsRelPushforward1 R r A A2 h2 pr1 push1) :
    push1 (relDiagClass c A2 h1 h2) = 1 := by
  let P := AddMonoidHom.mk' push1 Hp1.map_add
  have hP : ∀ z, push1 z = P z := fun z => rfl
  rw [relDiag_symm, relDiag_eq, SS, hP, map_sum]
  have : ∀ i ∈ range r, P (h2 ^ i * QQ (cA c A2) h1 (r - 1 - i)) =
      QQ (cA c A) h (r - 1 - i) * (if i = r - 1 then 1 else 0) := by
    intro i hi
    rw [mem_range] at hi
    rw [← e1, ← rh_QQ, ← hP, mul_comm (h2 ^ i), Hp1.proj_formula]
    congr 1
    exact Hp1.push_pow ⟨i, hi⟩
  rw [sum_congr rfl this]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (range r) (r - 1), if_pos (by simp; omega), Nat.sub_self, QQ_zero,
    cA_zero hr c hc0]

theorem uniq {r : ℕ} {A A2 : CommRAlg R} (h : A.carrier) (h1 h2 : A2.carrier)
    (pr1 pr2 : RAlgHom A A2) (push2 : A2.carrier → A.carrier)
    (e1 : pr1.toFun h = h1) (e2 : pr2.toFun h = h2)
    (hkun : ∀ z : A2.carrier, ∃ a : Fin r → Fin r → R,
      z = finSum (fun i : Fin r => finSum (fun j : Fin r =>
        A2.algebraMap (a i j) * h1 ^ i.val * h2 ^ j.val)))
    (Hp2 : IsRelPushforward2 R r A A2 h1 pr2 push2)
    (E : A2.carrier) (hE : ∀ x, push2 (pr1.toFun x * E) = 0) : E = 0 := by
  obtain ⟨e, hEe⟩ := hkun E
  obtain ⟨Bc, hBc⟩ : ∃ Bc : Fin r → A.carrier, ∀ i, pr2.toFun (Bc i) =
      ∑ j : Fin r, A2.algebraMap (e i j) * h2 ^ j.val :=
    ⟨fun i => finSum (fun j : Fin r => A.algebraMap (e i j) * h ^ j.val),
      fun i => by rw [hom_expand, e2]⟩
  have hEB : E = ∑ i : Fin r, pr2.toFun (Bc i) * h1 ^ i.val := by
    rw [hEe, finSum_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [hBc, sum_mul, finSum_eq]
    refine sum_congr rfl fun j _ => ?_
    ring
  let P := AddMonoidHom.mk' push2 Hp2.map_add
  have hP : ∀ z, push2 z = P z := fun z => rfl
  have G : ∀ m : ℕ, ∑ i : Fin r, Bc i * push2 (h1 ^ (m + i.val)) = 0 := by
    intro m
    have := hE (h ^ m)
    have hpm : pr1.toFun (h ^ m) = h1 ^ m := by
      rw [← rh_apply, map_pow, rh_apply, e1]
    rw [hpm, hEB, mul_sum, hP, map_sum] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [← hP, show h1 ^ m * (pr2.toFun (Bc i) * h1 ^ i.val) =
      pr2.toFun (Bc i) * h1 ^ (m + i.val) by ring, Hp2.proj_formula]
  have key : ∀ m, ∀ i : Fin r, r - 1 - i.val = m → Bc i = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i him
      have hi := i.isLt
      have Gm := G m
      rw [Finset.sum_eq_single i] at Gm
      · have h1r : push2 (h1 ^ (m + i.val)) = 1 := by
          rw [show push2 (h1 ^ (m + i.val)) = if m + i.val = r - 1 then 1 else 0 from
            Hp2.push_pow ⟨m + i.val, by omega⟩, if_pos (by omega)]
        rw [h1r, mul_one] at Gm
        exact Gm
      · intro i' _ hne
        have hv : i'.val ≠ i.val := fun hh => hne (Fin.ext hh)
        have hi' := i'.isLt
        by_cases hlt : i.val < i'.val
        · rw [ih (r - 1 - i'.val) (by omega) i' rfl, zero_mul]
        · have h0 : push2 (h1 ^ (m + i'.val)) = 0 := by
            rw [show push2 (h1 ^ (m + i'.val)) = if m + i'.val = r - 1 then 1 else 0 from
              Hp2.push_pow ⟨m + i'.val, by omega⟩, if_neg (by omega)]
          rw [h0, mul_zero]
      · intro hh; exact absurd (mem_univ i) hh
  rw [hEB]
  refine sum_eq_zero fun i _ => ?_
  rw [key _ i rfl, ← rh_apply, map_zero, zero_mul]

theorem dual {r : ℕ} (hr : 1 ≤ r) (c : Fin (r+1) → R) (hc0 : c ⟨0, by omega⟩ = 1)
    {A : CommRAlg R} (h : A.carrier) (push : A.carrier → R)
    (hrel : evalChernPoly c A h = 0) (Hp : IsFiberPushforward R r A h push) :
    ∀ i, i < r → ∀ j, j < r → push (h ^ i * QQ (cA c A) h (r - 1 - j)) = if i = j then 1 else 0 := by
  let P := AddMonoidHom.mk' push Hp.map_add
  have hP : ∀ z, push z = P z := fun z => rfl
  have pp : ∀ k, k < r → push (h ^ k) = if k = r - 1 then 1 else 0 :=
    fun k hk => Hp.push_pow ⟨k, hk⟩
  have hsm : ∀ a z, push (A.algebraMap a * z) = a * push z := Hp.map_smul
  intro i
  induction i with
  | zero =>
    intro _ j hj
    rw [pow_zero, one_mul, QQ, hP, map_sum]
    simp only [← hP, cA, hsm]
    rw [sum_congr rfl (g := fun l => if l = r - 1 then ccR c (r - 1 - j - l) else 0)]
    · rw [sum_ite_eq']
      by_cases hj0 : j = 0
      · subst hj0
        rw [if_pos (by rw [mem_range]; omega), if_pos rfl, Nat.sub_zero, Nat.sub_self,
          ← ccR_mk c 0 (by omega), hc0]
      · rw [if_neg (by rw [mem_range]; omega), if_neg (Ne.symm hj0)]
    · intro l hl
      rw [mem_range] at hl
      rw [pp l (by omega)]
      split_ifs <;> simp
  | succ i ih =>
    intro hi j hj
    have hq := QQ_succ (cA c A) h (r - 1 - j)
    rw [pow_succ, mul_assoc]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [show r - 1 - 0 + 1 = r by omega, ← evalChernPoly_eq, hrel] at hq
      have hh : h * QQ (cA c A) h (r - 1 - 0) = A.algebraMap (- ccR c r) := by
        rw [← ah_apply, map_neg, ah_apply, ← cA]
        exact eq_neg_of_add_eq_zero_left hq.symm
      rw [hh, mul_comm, hsm, pp i (by omega), if_neg (by omega), if_neg (by omega), mul_zero]
    · rw [show r - 1 - j + 1 = r - 1 - (j - 1) by omega] at hq
      have hh : h * QQ (cA c A) h (r - 1 - j) =
          QQ (cA c A) h (r - 1 - (j - 1)) + A.algebraMap (- ccR c (r - 1 - (j - 1))) := by
        rw [← ah_apply, map_neg, ah_apply, ← cA, hq]; ring
      rw [hh, mul_add, hP, map_add, ← hP, ← hP, ih (by omega) (j - 1) (by omega), mul_comm, hsm,
        pp i (by omega), if_neg (show ¬ (i = r - 1) by omega), mul_zero, add_zero]
      by_cases hij : i = j - 1
      · rw [if_pos hij, if_pos (by omega)]
      · rw [if_neg hij, if_neg (by omega)]

theorem cpd_eq {r : ℕ} (c : Fin (r+1) → R) (A : CommRAlg R) (h : A.carrier) :
    chernPolyDeriv c A h = DD (cA c A) h r := by
  have hn : ∀ n : ℕ, A.algebraMap (n : R) = (n : A.carrier) := fun n => map_natCast (ah A) n
  rw [chernPolyDeriv, finSum_eq, DD, Finset.sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [A.map_mul, hn, cA, ccR_mk c]

end bridge

section constr
variable {R : Type} [CommRing R]
open Polynomial TensorProduct

noncomputable def FP {r : ℕ} (c : Fin (r+1) → R) : R[X] :=
  ∑ k : Fin (r+1), C (c ⟨r - k.val, by omega⟩) * X ^ k.val

theorem FP_eq {r : ℕ} (hr : 1 ≤ r) (c : Fin (r+1) → R) (hc0 : c ⟨0, by omega⟩ = 1) :
    FP c = X ^ r + ∑ k : Fin r, C (c ⟨r - k.val, by omega⟩) * X ^ k.val := by
  rw [FP, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self]
  rw [hc0, C_1, one_mul, add_comm]

theorem FP_monic {r : ℕ} (hr : 1 ≤ r) (c : Fin (r+1) → R) (hc0 : c ⟨0, by omega⟩ = 1) :
    (FP c).Monic := by
  rw [FP_eq hr c hc0]
  exact monic_X_pow_add (degree_sum_fin_lt _)

theorem FP_natDegree [Nontrivial R] {r : ℕ} (hr : 1 ≤ r) (c : Fin (r+1) → R)
    (hc0 : c ⟨0, by omega⟩ = 1) : (FP c).natDegree = r := by
  rw [FP_eq hr c hc0, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt _

theorem FP_aeval {r : ℕ} (c : Fin (r+1) → R) (S : Type) [CommRing S] [Algebra R S] (s : S) :
    aeval s (FP c) = ∑ k : Fin (r+1), algebraMap R S (c ⟨r - k.val, by omega⟩) * s ^ k.val := by
  simp only [FP, map_sum, map_mul, aeval_C, map_pow, aeval_X]

abbrev mkA (B : Type) [CommRing B] [Algebra R B] : CommRAlg R where
  carrier := B
  instCommRing := inferInstance
  algebraMap := algebraMap R B
  map_zero := map_zero _
  map_one := map_one _
  map_add := map_add _
  map_mul := map_mul _

def mkHom {B C : Type} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C] (f : B →ₐ[R] C) :
    RAlgHom (mkA (R := R) B) (mkA C) where
  toFun := f
  map_one := map_one f
  map_add := map_add f
  map_mul := map_mul f
  commutes := f.commutes

theorem part1_gen {r : ℕ} (hr : 1 ≤ r) (c : Fin (r+1) → R)
    (B : Type) [CommRing B] [Algebra R B] (hB : B) (bA : Module.Basis (Fin r) R B)
    (hbA : ∀ i, bA i = hB ^ i.val)
    (hrel : ∑ k : Fin (r+1), algebraMap R B (c ⟨r - k.val, by omega⟩) * hB ^ k.val = 0)
    (hlift : ∀ (S : Type) [CommRing S] [Algebra R S] (s : S),
      ∑ k : Fin (r+1), algebraMap R S (c ⟨r - k.val, by omega⟩) * s ^ k.val = 0 →
      ∃ g : B →ₐ[R] S, g hB = s) :
    ∃ (A : CommRAlg R) (h : A.carrier) (A2 : CommRAlg R) (h1 h2 : A2.carrier)
       (pr1 pr2 : RAlgHom A A2) (push : A.carrier → R) (push1 push2 : A2.carrier → A.carrier),
       IsProjBundleRing R r c A h ∧ IsRelProdRing R r c A h A2 h1 h2 pr1 pr2 ∧
       IsFiberPushforward R r A h push ∧ IsRelPushforward1 R r A A2 h2 pr1 push1 ∧
       IsRelPushforward2 R r A A2 h1 pr2 push2 := by
  classical
  let πL : B →ₗ[R] R := bA.coord ⟨r - 1, by omega⟩
  have hπ : ∀ k : Fin r, πL (hB ^ k.val) = if k.val = r - 1 then 1 else 0 := by
    intro k
    rw [← hbA]
    simp only [πL, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Fin.ext_iff]
  have hrepr1 : ∀ (x : B) (a : Fin r → R),
      (x = ∑ i : Fin r, algebraMap R B (a i) * hB ^ i.val) ↔ x = ∑ i, a i • bA i := by
    intro x a
    simp only [Algebra.smul_def, hbA]
  have hspanA : ∀ x : B, x = ∑ i : Fin r, algebraMap R B (bA.repr x i) * hB ^ i.val := by
    intro x
    rw [hrepr1]; exact (bA.sum_repr x).symm
  have hspanA' : ∀ x : (mkA (R := R) B).carrier, ∃ a : Fin r → R,
      x = finSum (fun i : Fin r => (mkA (R := R) B).algebraMap (a i) * hB ^ i.val) :=
    fun x => ⟨fun i => bA.repr x i, by rw [finSum_eq]; exact hspanA x⟩
  let BB := bA.tensorProduct bA
  have hterm : ∀ (a : R) (i j : Fin r), algebraMap R (B ⊗[R] B) a * (hB ⊗ₜ[R] (1:B)) ^ i.val *
      ((1:B) ⊗ₜ[R] hB) ^ j.val = a • BB (i, j) := by
    intro a i j
    rw [Module.Basis.tensorProduct_apply, hbA, hbA, Algebra.smul_def,
      Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hrepr2 : ∀ (z : B ⊗[R] B) (a : Fin r → Fin r → R),
      (z = ∑ i : Fin r, ∑ j : Fin r, algebraMap R (B ⊗[R] B) (a i j) * (hB ⊗ₜ[R] (1:B)) ^ i.val *
        ((1:B) ⊗ₜ[R] hB) ^ j.val) ↔ z = ∑ p : Fin r × Fin r, a p.1 p.2 • BB p := by
    intro z a
    simp only [hterm, Fintype.sum_prod_type]
  have hspan2 : ∀ z : B ⊗[R] B, z = ∑ i : Fin r, ∑ j : Fin r,
      algebraMap R (B ⊗[R] B) (BB.repr z (i, j)) * (hB ⊗ₜ[R] (1:B)) ^ i.val *
        ((1:B) ⊗ₜ[R] hB) ^ j.val := by
    intro z
    exact (hrepr2 z (fun i j => BB.repr z (i, j))).mpr (BB.sum_repr z).symm
  have hspan2' : ∀ z : (mkA (R := R) (B ⊗[R] B)).carrier, ∃ a : Fin r → Fin r → R,
      z = finSum (fun i : Fin r => finSum (fun j : Fin r =>
        (mkA (R := R) (B ⊗[R] B)).algebraMap (a i j) * (hB ⊗ₜ[R] (1:B)) ^ i.val *
          ((1:B) ⊗ₜ[R] hB) ^ j.val)) :=
    fun z => ⟨fun i j => BB.repr z (i, j), by simp only [finSum_eq]; exact hspan2 z⟩
  have hchern : ∑ k : Fin (r+1), algebraMap R (B ⊗[R] B) (c ⟨r - k.val, by omega⟩) *
      (hB ⊗ₜ[R] (1:B)) ^ k.val = 0 := by
    have := congrArg (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B) hrel
    rw [map_sum, map_zero] at this
    simpa only [map_mul, map_pow, AlgHom.commutes, Algebra.TensorProduct.includeLeft_apply]
      using this
  have hchern2 : ∑ k : Fin (r+1), algebraMap R (B ⊗[R] B) (c ⟨r - k.val, by omega⟩) *
      ((1:B) ⊗ₜ[R] hB) ^ k.val = 0 := by
    have := congrArg (Algebra.TensorProduct.includeRight : B →ₐ[R] B ⊗[R] B) hrel
    rw [map_sum, map_zero] at this
    simpa only [map_mul, map_pow, AlgHom.commutes, Algebra.TensorProduct.includeRight_apply]
      using this
  refine ⟨mkA B, hB, mkA (B ⊗[R] B), hB ⊗ₜ[R] (1:B), (1:B) ⊗ₜ[R] hB,
    mkHom Algebra.TensorProduct.includeLeft, mkHom Algebra.TensorProduct.includeRight,
    fun x => πL x,
    fun z => TensorProduct.rid R B (LinearMap.lTensor B πL z),
    fun z => TensorProduct.lid R B (LinearMap.rTensor B πL z), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · show finSum (fun k : Fin (r+1) => algebraMap R B (c ⟨r - k.val, by omega⟩) * hB ^ k.val) = 0
      rw [finSum_eq]; exact hrel
    · intro S s hs
      let _ : Algebra R S.carrier := (ah S).toAlgebra
      have hs' : ∑ k : Fin (r+1), algebraMap R S.carrier (c ⟨r - k.val, by omega⟩) * s ^ k.val
          = 0 := by
        rw [evalChernPoly, finSum_eq] at hs; exact hs
      obtain ⟨g, hg⟩ := hlift S.carrier s hs'
      refine ⟨⟨g, map_one g, map_add g, map_mul g, g.commutes⟩, hg, fun ψ hψ x => ?_⟩
      exact hom_ext1 (r := r) hB hspanA' ψ _ (hψ.trans hg.symm) x
    · intro x
      refine ⟨fun i => bA.repr x i, ?_, ?_⟩
      · show x = finSum (fun i : Fin r => algebraMap R B (bA.repr x i) * hB ^ i.val)
        rw [finSum_eq]; exact hspanA x
      · intro b hb i
        have hb' : x = ∑ i : Fin r, algebraMap R B (b i) * hB ^ i.val := by
          rw [← finSum_eq]; exact hb
        rw [hrepr1] at hb'
        rw [hb', bA.repr_sum_self]
  · refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · show finSum (fun k : Fin (r+1) => algebraMap R (B ⊗[R] B) (c ⟨r - k.val, by omega⟩) *
        (hB ⊗ₜ[R] (1:B)) ^ k.val) = 0
      rw [finSum_eq]; exact hchern
    · show finSum (fun k : Fin (r+1) => algebraMap R (B ⊗[R] B) (c ⟨r - k.val, by omega⟩) *
        ((1:B) ⊗ₜ[R] hB) ^ k.val) = 0
      rw [finSum_eq]; exact hchern2
    · intro S s1 s2 hs1 hs2
      let _ : Algebra R S.carrier := (ah S).toAlgebra
      have hs1' : ∑ k : Fin (r+1), algebraMap R S.carrier (c ⟨r - k.val, by omega⟩) * s1 ^ k.val
          = 0 := by
        rw [evalChernPoly, finSum_eq] at hs1; exact hs1
      have hs2' : ∑ k : Fin (r+1), algebraMap R S.carrier (c ⟨r - k.val, by omega⟩) * s2 ^ k.val
          = 0 := by
        rw [evalChernPoly, finSum_eq] at hs2; exact hs2
      obtain ⟨g1, hg1⟩ := hlift S.carrier s1 hs1'
      obtain ⟨g2, hg2⟩ := hlift S.carrier s2 hs2'
      let g := Algebra.TensorProduct.productMap g1 g2
      have hgl : g (hB ⊗ₜ[R] (1:B)) = s1 := by
        simp only [g, Algebra.TensorProduct.productMap_left_apply, hg1]
      have hgr : g ((1:B) ⊗ₜ[R] hB) = s2 := by
        simp only [g, Algebra.TensorProduct.productMap_right_apply, hg2]
      refine ⟨⟨g, map_one g, map_add g, map_mul g, g.commutes⟩, hgl, hgr,
        fun ψ hψ1 hψ2 x => ?_⟩
      exact hom_ext2 (r := r) _ _ hspan2' ψ _ (hψ1.trans hgl.symm) (hψ2.trans hgr.symm) x
    · intro z
      refine ⟨fun i j => BB.repr z (i, j), ?_, ?_⟩
      · simp only [finSum_eq]; exact hspan2 z
      · intro b hb i j
        have hb' : z = ∑ i : Fin r, ∑ j : Fin r, algebraMap R (B ⊗[R] B) (b i j) *
            (hB ⊗ₜ[R] (1:B)) ^ i.val * ((1:B) ⊗ₜ[R] hB) ^ j.val := by
          simp only [finSum_eq] at hb; exact hb
        rw [hrepr2] at hb'
        rw [hb', BB.repr_sum_self]
  · refine ⟨fun x y => map_add πL x y, fun a x => ?_, fun k => hπ k⟩
    show πL (algebraMap R B a * x) = a * πL x
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  · refine ⟨fun x y => ?_, fun y x => ?_, fun k => ?_⟩
    · show TensorProduct.rid R B (LinearMap.lTensor B πL ((x : B ⊗[R] B) + y)) =
        TensorProduct.rid R B (LinearMap.lTensor B πL x) +
          TensorProduct.rid R B (LinearMap.lTensor B πL y)
      rw [map_add, map_add]
    · revert x
      show ∀ x : B ⊗[R] B, TensorProduct.rid R B (LinearMap.lTensor B πL ((y ⊗ₜ[R] (1:B)) * x)) =
        y * TensorProduct.rid R B (LinearMap.lTensor B πL x)
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.lTensor_tmul,
          LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, mul_smul_comm]
      | add x1 x2 ih1 ih2 => rw [mul_add, map_add, map_add, ih1, ih2, map_add, map_add, mul_add]
    · show TensorProduct.rid R B (LinearMap.lTensor B πL (((1:B) ⊗ₜ[R] hB) ^ k.val)) =
        if k.val = r - 1 then 1 else 0
      rw [Algebra.TensorProduct.tmul_pow, one_pow, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        hπ k]
      split_ifs <;> simp
  · refine ⟨fun x y => ?_, fun y x => ?_, fun k => ?_⟩
    · show TensorProduct.lid R B (LinearMap.rTensor B πL ((x : B ⊗[R] B) + y)) =
        TensorProduct.lid R B (LinearMap.rTensor B πL x) +
          TensorProduct.lid R B (LinearMap.rTensor B πL y)
      rw [map_add, map_add]
    · revert x
      show ∀ x : B ⊗[R] B, TensorProduct.lid R B (LinearMap.rTensor B πL (((1:B) ⊗ₜ[R] y) * x)) =
        y * TensorProduct.lid R B (LinearMap.rTensor B πL x)
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, mul_smul_comm]
      | add x1 x2 ih1 ih2 => rw [mul_add, map_add, map_add, ih1, ih2, map_add, map_add, mul_add]
    · show TensorProduct.lid R B (LinearMap.rTensor B πL ((hB ⊗ₜ[R] (1:B)) ^ k.val)) =
        if k.val = r - 1 then 1 else 0
      rw [Algebra.TensorProduct.tmul_pow, one_pow, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        hπ k]
      split_ifs <;> simp

end constr

end W18K

theorem OMA.solution : type_of% @OMA.S_mo_239965.main := by
  intro R _ r hr c hc0
  refine ⟨?_, ?_⟩
  · obtain ⟨bA, hbA⟩ : ∃ bA : Module.Basis (Fin r) R (AdjoinRoot (W18K.FP c)),
        ∀ i, bA i = AdjoinRoot.root (W18K.FP c) ^ i.val := by
      rcases subsingleton_or_nontrivial R with hR | hR
      · haveI : Subsingleton (AdjoinRoot (W18K.FP c)) := Module.subsingleton R _
        exact ⟨Module.Basis.ofEquivFun (LinearEquiv.ofSubsingleton _ _),
          fun i => Subsingleton.elim _ _⟩
      · have hdim : (AdjoinRoot.powerBasis' (W18K.FP_monic hr c hc0)).dim = r := by
          rw [AdjoinRoot.powerBasis'_dim, W18K.FP_natDegree hr c hc0]
        refine ⟨(AdjoinRoot.powerBasis' (W18K.FP_monic hr c hc0)).basis.reindex (finCongr hdim),
          fun i => ?_⟩
        rw [Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
        simp
    refine W18K.part1_gen hr c (AdjoinRoot (W18K.FP c)) (AdjoinRoot.root _) bA hbA ?_ ?_
    · rw [← W18K.FP_aeval, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · intro S _ _ s hs
      rw [← W18K.FP_aeval] at hs
      refine ⟨AdjoinRoot.liftAlgHom (W18K.FP c) (Algebra.ofId R S) s ?_,
        AdjoinRoot.liftAlgHom_root _ _ _ _⟩
      rw [Polynomial.aeval_def] at hs
      exact hs
  · intro A h A2 h1 h2 pr1 pr2 push push1 push2 HA HA2 Hp Hp1 Hp2
    intro Δ
    have hspan : ∀ x : A.carrier, ∃ a : Fin r → R,
        x = finSum (fun i : Fin r => A.algebraMap (a i) * h ^ i.val) :=
      fun x => (HA.basis_repr x).imp fun a ha => ha.1
    have hkun : ∀ z : A2.carrier, ∃ a : Fin r → Fin r → R,
        z = finSum (fun i : Fin r => finSum (fun j : Fin r =>
          A2.algebraMap (a i j) * h1 ^ i.val * h2 ^ j.val)) :=
      fun z => (HA2.kunneth_basis z).imp fun a ha => ha.1
    have hann : (h1 - h2) * Δ = 0 := W18K.diag_annih c A2 h1 h2 HA2.chern_rel1 HA2.chern_rel2
    have ha : ∀ x, pr1.toFun x * Δ = pr2.toFun x * Δ :=
      W18K.annih h h1 h2 pr1 pr2 hspan HA2.pr1_h HA2.pr2_h Δ hann
    have hp2 : push2 Δ = 1 := W18K.push2_diag hr c hc0 h h1 h2 pr2 push2 HA2.pr2_h Hp2
    have hp1 : push1 Δ = 1 := W18K.push1_diag hr c hc0 h h1 h2 pr1 push1 HA2.pr1_h Hp1
    have hb2 : ∀ x, push2 (pr1.toFun x * Δ) = x := fun x => by
      rw [ha, Hp2.proj_formula, hp2, mul_one]
    have hb1 : ∀ x, push1 (pr2.toFun x * Δ) = x := fun x => by
      rw [← ha, Hp1.proj_formula, hp1, mul_one]
    refine ⟨fun x => by rw [sub_mul, ha, sub_self], fun x => ⟨hb2 x, hb1 x⟩, ?_, ?_, ?_, ?_⟩
    · -- (c)
      intro Δ' H
      have H1 : ∀ x, push2 (pr1.toFun x * Δ') = x := by
        rcases H with H | ⟨Ha, Hb⟩
        · exact H
        · intro x
          rw [W18K.annih h h1 h2 pr1 pr2 hspan HA2.pr1_h HA2.pr2_h Δ' Ha x, Hp2.proj_formula, Hb,
            mul_one]
      have hsub : ∀ a b, push2 (a - b) = push2 a - push2 b :=
        fun a b => (AddMonoidHom.mk' push2 Hp2.map_add).map_sub a b
      have := W18K.uniq h h1 h2 pr1 pr2 push2 HA2.pr1_h HA2.pr2_h hkun Hp2 (Δ' - Δ)
        (fun x => by rw [mul_sub, hsub, H1, hb2, sub_self])
      exact sub_eq_zero.mp this
    · -- (d)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [W18K.quot_eq]
        show W18K.QQ (W18K.cA c A) h 0 = 1
        rw [W18K.QQ_zero, W18K.cA_zero hr c hc0]
      · intro m hm
        rw [W18K.quot_eq, W18K.quot_eq, W18K.ccR_mk c]
        show W18K.QQ (W18K.cA c A) h m.val - h * W18K.QQ (W18K.cA c A) h (m.val - 1) =
          A.algebraMap (W18K.ccR c m.val)
        obtain ⟨k, hk⟩ : ∃ k, m.val = k + 1 := ⟨m.val - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, W18K.QQ_succ, W18K.cA]; ring
      · rw [W18K.quot_eq, W18K.ccR_mk c]
        show h * W18K.QQ (W18K.cA c A) h (r - 1) + A.algebraMap (W18K.ccR c r) = 0
        have hq := W18K.QQ_succ (W18K.cA c A) h (r - 1)
        rw [show r - 1 + 1 = r by omega, ← W18K.evalChernPoly_eq, HA.chern_rel] at hq
        rw [← W18K.cA, hq]
      · show relDiagClass c A2 h1 h2 = _
        rw [W18K.finSum_eq, W18K.relDiag_eq, W18K.SS, Finset.sum_range]
        refine sum_congr rfl fun i _ => ?_
        rw [W18K.quot_eq, W18K.rh_QQ, HA2.pr2_h]
      · show relDiagClass c A2 h1 h2 = _
        rw [W18K.relDiag_symm, W18K.finSum_eq, W18K.relDiag_eq, W18K.SS, Finset.sum_range]
        refine sum_congr rfl fun i _ => ?_
        rw [W18K.quot_eq, W18K.rh_QQ, HA2.pr1_h, mul_comm]
    · -- (e)
      intro i j
      rw [W18K.quot_eq]
      show push (h ^ i.val * W18K.QQ (W18K.cA c A) h (r - 1 - j.val)) = _
      rw [W18K.dual hr c hc0 h push HA.chern_rel Hp i.val i.isLt j.val j.isLt]
      simp only [Fin.ext_iff]
    · -- (f)
      intro δ hd1 hd2
      have hδ : δ.toFun Δ = chernPolyDeriv c A h := by
        show δ.toFun (relDiagClass c A2 h1 h2) = _
        rw [W18K.relDiag_eq, W18K.rh_SS, hd1, hd2, W18K.SS_diag, W18K.cpd_eq]
      refine ⟨hδ, ?_⟩
      rw [hδ, chernPolyDeriv, W18K.finSum_eq]
      let P := AddMonoidHom.mk' push Hp.map_add
      have hP : ∀ z, push z = P z := fun z => rfl
      rw [hP, map_sum]
      simp only [← hP, Hp.map_smul]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · show ((r - 0 : ℕ) : R) * c ⟨0, by omega⟩ * push (h ^ (r - 1 - 0)) = r
        rw [hc0, Nat.sub_zero, Nat.sub_zero, show push (h ^ (r - 1)) = 1 by
          simpa using Hp.push_pow ⟨r - 1, by omega⟩]
        ring
      · intro k _ hk
        have hk' : k.val ≠ 0 := fun hh => hk (Fin.ext hh)
        have := k.isLt
        rw [show push (h ^ (r - 1 - k.val)) = if r - 1 - k.val = r - 1 then 1 else 0 from
          Hp.push_pow ⟨r - 1 - k.val, by omega⟩, if_neg (by omega), mul_zero]
      · intro hh; exact absurd (mem_univ _) hh
