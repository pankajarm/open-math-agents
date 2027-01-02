import OMAStatements.S_oeis_a396805_c2
import Mathlib

/-!
Proof of the completing edition of A396805.
(i) The disproof of the mod 5 conjecture is copied from upstream main (proofs/oeis-a396805.lean).
(ii), (iii) Hurwitz series mod p (p = 2, 3) spanned by the basis sequences `bas r k`, the
coefficients of x^r E^k with E = exp(x^p/p!). Lucas' theorem gives the binomial product of two
such sequences (`prod_cl`); the chain rule for the composition (`comp_succ`) and a finite table of
compositions with the reduced series (`comp_cl`, checked entrywise by `decide`) give the five
iterates and the exponential, and the fixed-point equation A = x exp(A^5) then holds mod p.
-/

open Finset

namespace H7

variable {p : ℕ} [hp : Fact p.Prime]

/-- basis element `x^r E^k` of the class: coefficient sequence -/
def bas (r : ℕ) (k : ZMod p) (n : ℕ) : ZMod p :=
  if n % p = r then (r.factorial : ZMod p) * k ^ (n / p) else 0

lemma lucas (n j : ℕ) : ((n.choose j : ℕ) : ZMod p) =
    ((n % p).choose (j % p) : ZMod p) * ((n / p).choose (j / p) : ZMod p) := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma reindex (n r : ℕ) (hr : r ≤ n % p) (T : ℕ → ZMod p)
    (hT : ∀ j, j % p ≠ r → T j = 0) :
    ∑ j ∈ range (n + 1), T j = ∑ i ∈ range (n / p + 1), T (p * i + r) := by
  have hp0 : 0 < p := hp.out.pos
  have hrp : r < p := lt_of_le_of_lt hr (Nat.mod_lt _ hp0)
  have hinj : Set.InjOn (fun i => p * i + r) (range (n / p + 1) : Set ℕ) := by
    intro a _ b _ h; simp only at h; have := Nat.eq_of_mul_eq_mul_left hp0 (by omega : p * a = p * b); exact this
  rw [← sum_image (f := T) (fun a ha b hb h => hinj ha hb h)]
  symm
  apply sum_subset
  · intro j hj
    simp only [mem_image, mem_range] at hj ⊢
    obtain ⟨i, hi, rfl⟩ := hj
    have := Nat.div_add_mod n p
    have : p * i ≤ p * (n / p) := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro j hj hj'
    apply hT
    intro hjr
    apply hj'
    simp only [mem_image, mem_range] at hj ⊢
    refine ⟨j / p, ?_, ?_⟩
    · have : j / p ≤ n / p := Nat.div_le_div_right (by omega)
      omega
    · have := Nat.div_add_mod j p; omega

lemma prod_bas (r0 r1 : ℕ) (hr0 : r0 < p) (hr1 : r1 < p) (k l : ZMod p) (n : ℕ) :
    ∑ j ∈ range (n + 1), ((n.choose j : ℕ) : ZMod p) * bas r0 k j * bas r1 l (n - j) =
      if r0 + r1 < p then bas (r0 + r1) (k + l) n else 0 := by
  have hp0 : 0 < p := hp.out.pos
  set s := n % p with hs
  set m := n / p with hm
  have hnsm : n = p * m + s := (Nat.div_add_mod n p).symm
  by_cases hrs : r0 ≤ s
  · rw [reindex n r0 hrs]
    swap
    · intro j hj; simp [bas, hj]
    have hterm : ∀ i ∈ range (m + 1),
        ((n.choose (p * i + r0) : ℕ) : ZMod p) * bas r0 k (p * i + r0) * bas r1 l (n - (p * i + r0))
          = if s = r0 + r1 then ((s.factorial : ℕ) : ZMod p) * (((m.choose i : ℕ) : ZMod p) * k ^ i * l ^ (m - i)) else 0 := by
      intro i hi
      rw [mem_range] at hi
      have e1 : (p * i + r0) % p = r0 := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr0
      have e2 : (p * i + r0) / p = i := by
        rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt hr0, add_zero]
      have hsp : s < p := Nat.mod_lt _ hp0
      have e3 : n - (p * i + r0) = p * (m - i) + (s - r0) := by
        rw [hnsm]
        have : p * i ≤ p * m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_sub]; omega
      have e4 : (n - (p * i + r0)) % p = s - r0 := by
        rw [e3, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      have e5 : (n - (p * i + r0)) / p = m - i := by
        rw [e3, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), add_zero]
      rw [lucas n, e1, e2, ← hs, ← hm]
      simp only [bas, e1, e2, e4, e5, if_true]
      split_ifs with h1 h2 h2
      · have : s.factorial = s.choose r0 * r0.factorial * r1.factorial := by
          rw [h2, ← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r0 r1), Nat.add_sub_cancel_left]
        rw [this]; push_cast; ring
      · omega
      · omega
      · simp
    rw [sum_congr rfl hterm]
    by_cases h : s = r0 + r1
    · have hlt : r0 + r1 < p := by rw [← h]; exact Nat.mod_lt _ hp0
      rw [if_pos hlt, bas, if_pos h.symm.symm]
      simp only [h, if_true, ← mul_sum]
      rw [add_pow]
      congr 1
      apply sum_congr rfl; intro i _; ring
    · simp only [h, if_false, sum_const_zero]
      split_ifs
      · simp [bas, ← hs, Ne.symm h, h]
      · rfl
  · rw [sum_eq_zero]
    · split_ifs
      · simp only [bas]; rw [if_neg (by omega)]
      · rfl
    intro j _
    by_cases hj : j % p = r0
    · rw [lucas n j, hj, ← hs, Nat.choose_eq_zero_of_lt (by omega)]; simp
    · simp [bas, hj]


variable [NeZero p]

/-- a class element `Σ c r k x^r E^k`, evaluated as a coefficient sequence -/
def cl (c : Fin p → ZMod p → ZMod p) (n : ℕ) : ZMod p :=
  ∑ x : Fin p × ZMod p, c x.1 x.2 * bas x.1 x.2 n

def cmul (c d : Fin p → ZMod p → ZMod p) (r : Fin p) (k : ZMod p) : ZMod p :=
  ∑ x : Fin p × ZMod p, ∑ y : Fin p × ZMod p,
    if x.1.val + y.1.val = r.val ∧ x.2 + y.2 = k then c x.1 x.2 * d y.1 y.2 else 0

lemma prod_cl (c d : Fin p → ZMod p → ZMod p) (n : ℕ) :
    ∑ j ∈ range (n + 1), ((n.choose j : ℕ) : ZMod p) * cl c j * cl d (n - j) = cl (cmul c d) n := by
  have lhs : ∑ j ∈ range (n + 1), ((n.choose j : ℕ) : ZMod p) * cl c j * cl d (n - j)
      = ∑ x : Fin p × ZMod p, ∑ y : Fin p × ZMod p, c x.1 x.2 * d y.1 y.2 *
          (if x.1.val + y.1.val < p then bas (x.1.val + y.1.val) (x.2 + y.2) n else 0) := by
    have e : ∀ j, ((n.choose j : ℕ) : ZMod p) * cl c j * cl d (n - j) =
        ∑ x : Fin p × ZMod p, ∑ y : Fin p × ZMod p, c x.1 x.2 * d y.1 y.2 *
          (((n.choose j : ℕ) : ZMod p) * bas x.1 x.2 j * bas y.1 y.2 (n - j)) := by
      intro j; simp only [cl]; rw [mul_assoc, sum_mul_sum, mul_sum]
      apply sum_congr rfl; intro x _; rw [mul_sum]
      apply sum_congr rfl; intro y _; ring
    rw [sum_congr rfl (fun j _ => e j), sum_comm]
    apply sum_congr rfl; intro x _
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    rw [← mul_sum, prod_bas x.1.val y.1.val x.1.isLt y.1.isLt x.2 y.2 n]
  rw [lhs]
  simp only [cl, cmul, sum_mul]
  symm
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  simp only [ite_mul, zero_mul]
  split_ifs with h
  · rw [sum_eq_single (⟨⟨x.1.val + y.1.val, h⟩, x.2 + y.2⟩ : Fin p × ZMod p)]
    · simp
    · intro z _ hz
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hz
      ext
      · simp [h1]
      · simp [h2]
    · intro h'; exact absurd (mem_univ _) h'
  · rw [mul_zero]
    apply sum_eq_zero; intro z _
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact h (h1 ▸ z.1.isLt)


omit [NeZero p] in
lemma two_le : 2 ≤ p := hp.out.two_le

lemma bas_succ (r : ℕ) (hr : r < p) (k : ZMod p) (n : ℕ) :
    bas r k (n + 1) = if r = 0 then -k * bas (p - 1) k n else (r : ZMod p) * bas (r - 1) k n := by
  have hp0 : 0 < p := hp.out.pos
  have h2 := two_le (p := p)
  obtain ⟨m, s, hs, rfl⟩ : ∃ m s, s < p ∧ n = p * m + s := ⟨n / p, n % p, Nat.mod_lt _ hp0, (Nat.div_add_mod n p).symm⟩
  have e1 : (p * m + s) % p = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have e2 : (p * m + s) / p = m := by rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt hs, add_zero]
  by_cases hs1 : s + 1 < p
  · have f1 : (p * m + s + 1) % p = s + 1 := by rw [add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hs1]
    have f2 : (p * m + s + 1) / p = m := by rw [add_assoc, Nat.mul_add_div hp0, Nat.div_eq_of_lt hs1, add_zero]
    simp only [bas, f1, f2, e1, e2]
    split_ifs with h1 h2 h3 h3 <;> try omega
    · subst h1; rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
    all_goals simp
  · have hsp : s = p - 1 := by omega
    have f1 : (p * m + s + 1) % p = 0 := by
      rw [show p * m + s + 1 = p * (m + 1) by rw [hsp, Nat.mul_succ]; omega, Nat.mul_mod_right]
    have f2 : (p * m + s + 1) / p = m + 1 := by
      rw [show p * m + s + 1 = p * (m + 1) by rw [hsp, Nat.mul_succ]; omega, Nat.mul_div_cancel_left _ hp0]
    simp only [bas, f1, f2, e1, e2]
    split_ifs with h1 h2 h3 h3 <;> try omega
    · rw [← h1, ← hsp, hsp, ZMod.wilsons_lemma]; simp [pow_succ]; ring
    all_goals simp

/-- derivative on classes -/
def cder (c : Fin p → ZMod p → ZMod p) (r : Fin p) (k : ZMod p) : ZMod p :=
  if h : r.val + 1 < p then ((r.val + 1 : ℕ) : ZMod p) * c ⟨r.val + 1, h⟩ k
  else -k * c ⟨0, hp.out.pos⟩ k

lemma cl_succ (c : Fin p → ZMod p → ZMod p) (n : ℕ) : cl c (n + 1) = cl (cder c) n := by
  have h2 := two_le (p := p)
  let σ : Fin p × ZMod p ≃ Fin p × ZMod p := (Equiv.addRight (1 : Fin p)).prodCongr (Equiv.refl _)
  have h1v : (1 : Fin p).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  unfold cl
  rw [← Equiv.sum_comp σ]
  apply sum_congr rfl
  rintro ⟨r, k⟩ _
  simp only [σ, Equiv.prodCongr_apply, Equiv.coe_addRight, Equiv.coe_refl, Prod.map, id]
  have hv : (r + 1).val = (r.val + 1) % p := by rw [Fin.val_add, h1v]
  rw [bas_succ _ (r + 1).isLt]
  unfold cder
  by_cases hr : r.val + 1 < p
  · have e : (r + 1) = ⟨r.val + 1, hr⟩ := Fin.ext (by rw [hv, Nat.mod_eq_of_lt hr])
    rw [dif_pos hr, e]
    simp only
    rw [if_neg (by omega), Nat.add_sub_cancel]
    push_cast; ring
  · have hr' : r.val = p - 1 := by have := r.isLt; omega
    have e : (r + 1) = ⟨0, hp.out.pos⟩ := Fin.ext (by rw [hv]; simp only; rw [show r.val + 1 = p by omega, Nat.mod_self])
    rw [dif_neg hr, e]
    simp only
    simp only [if_true]
    rw [hr']
    ring

end H7
namespace OMA.A396805C2

open OMA.S_oeis_a396805_c2 Finset

section ops
variable {R : Type*} [CommRing R]

def dp (G : ℕ → R) : ℕ → ℕ → R
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 => ∑ j ∈ range (n + 1), (Nat.choose n j : R) * G (j + 1) * dp G k (n - j)

def comp (F G : ℕ → R) (n : ℕ) : R := ∑ k ∈ range (n + 1), F k * dp G k n

def iter (F : ℕ → R) : ℕ → ℕ → R
  | 0 => fun n => if n = 1 then 1 else 0
  | k + 1 => comp (iter F k) F

def ex (F : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => ∑ j : Fin (n + 1), (Nat.choose n j.1 : R) * F (j.1 + 1) * ex F (n - j.1)
termination_by n => n

lemma cast_dp (G : ℕ → ℤ) : ∀ k n, ((egfDivPow G k n : ℤ) : R) = dp (fun m => (G m : R)) k n
  | 0, n => by simp only [egfDivPow, dp]; split_ifs <;> simp
  | k + 1, 0 => by simp [egfDivPow, dp]
  | k + 1, n + 1 => by
    rw [egfDivPow, dp]; push_cast
    apply sum_congr rfl; intro j _; rw [cast_dp G k (n - j)]

lemma cast_comp (F G : ℕ → ℤ) (n : ℕ) :
    ((egfComp F G n : ℤ) : R) = comp (fun m => (F m : R)) (fun m => (G m : R)) n := by
  rw [egfComp, comp]; push_cast
  apply sum_congr rfl; intro j _; rw [cast_dp]

lemma cast_iter (F : ℕ → ℤ) : ∀ k n, ((egfIter F k n : ℤ) : R) = iter (fun m => (F m : R)) k n
  | 0, n => by simp only [egfIter, iter]; split_ifs <;> simp
  | k + 1, n => by
    rw [egfIter, iter, cast_comp]
    congr 1; funext m; exact cast_iter F k m

lemma cast_ex (F : ℕ → ℤ) : ∀ n, ((egfExp F n : ℤ) : R) = ex (fun m => (F m : R)) n
  | 0 => by rw [egfExp, ex]; simp
  | n + 1 => by
    rw [egfExp, ex]; push_cast
    apply sum_congr rfl; intro j _; rw [cast_ex F (n - j.1)]

lemma dp_eq_zero (G : ℕ → R) : ∀ k n, n < k → dp G k n = 0
  | 0, n, h => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, _ => by simp [dp]
  | k + 1, n + 1, h => by
    rw [dp]; apply sum_eq_zero; intro j hj
    rw [dp_eq_zero G k (n - j) (by omega), mul_zero]

lemma dp_local (G G' : ℕ → R) (N : ℕ) (h : ∀ m ≤ N, G m = G' m) :
    ∀ k n, n ≤ N → dp G k n = dp G' k n
  | 0, n, _ => by simp [dp]
  | k + 1, 0, _ => by simp [dp]
  | k + 1, n + 1, hn => by
    rw [dp, dp]; apply sum_congr rfl; intro j hj
    rw [mem_range] at hj
    rw [h (j + 1) (by omega), dp_local G G' N h k (n - j) (by omega)]

lemma comp_local (F F' G G' : ℕ → R) (N : ℕ) (hF : ∀ m ≤ N, F m = F' m) (hG : ∀ m ≤ N, G m = G' m)
    (n : ℕ) (hn : n ≤ N) : comp F G n = comp F' G' n := by
  rw [comp, comp]; apply sum_congr rfl; intro j hj
  rw [mem_range] at hj
  rw [hF j (by omega), dp_local G G' N hG j n hn]

lemma iter_local (F F' : ℕ → R) (N : ℕ) (h : ∀ m ≤ N, F m = F' m) :
    ∀ k n, n ≤ N → iter F k n = iter F' k n
  | 0, n, _ => rfl
  | k + 1, n, hn => by
    rw [iter, iter]
    exact comp_local _ _ _ _ N (fun m hm => iter_local F F' N h k m hm) h n hn

lemma ex_local (F F' : ℕ → R) (N : ℕ) (h : ∀ m ≤ N, F m = F' m) :
    ∀ n, n ≤ N → ex F n = ex F' n
  | 0, _ => by rw [ex, ex]
  | n + 1, hn => by
    rw [ex, ex]; apply sum_congr rfl; intro j _
    have := j.isLt
    rw [h (j.1 + 1) (by omega), ex_local F F' N h (n - j.1) (by omega)]

lemma ex_succ (F : ℕ → R) (n : ℕ) :
    ex F (n + 1) = ∑ j ∈ range (n + 1), (Nat.choose n j : R) * F (j + 1) * ex F (n - j) := by
  rw [ex, Fin.sum_univ_eq_sum_range (fun j => (Nat.choose n j : R) * F (j + 1) * ex F (n - j))]

lemma comp_zero (F G : ℕ → R) : comp F G 0 = F 0 := by simp [comp, dp]

lemma comp_succ (F G : ℕ → R) (n : ℕ) :
    comp F G (n + 1) = ∑ j ∈ range (n + 1), (Nat.choose n j : R) * G (j + 1) *
      comp (fun k => F (k + 1)) G (n - j) := by
  rw [comp, sum_range_succ', show dp G 0 (n + 1) = 0 by simp [dp], mul_zero, add_zero]
  simp only [dp, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro j hj
  rw [mem_range] at hj
  rw [comp, mul_sum]
  symm
  rw [← sum_subset (range_subset_range.2 (by omega : n - j + 1 ≤ n + 1))]
  · apply sum_congr rfl; intro k _; ring
  · intro k hk hk'
    simp only [mem_range] at hk hk'
    rw [dp_eq_zero G k (n - j) (by omega)]; ring

lemma comp_add (F F' G : ℕ → R) (n : ℕ) : comp (fun k => F k + F' k) G n = comp F G n + comp F' G n := by
  simp [comp, add_mul, sum_add_distrib]

lemma comp_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → R) (G : ℕ → R) (n : ℕ) :
    comp (fun k => ∑ i ∈ s, F i k) G n = ∑ i ∈ s, comp (F i) G n := by
  simp only [comp, sum_mul]; rw [sum_comm]

lemma comp_smul (a : R) (F G : ℕ → R) (n : ℕ) : comp (fun k => a * F k) G n = a * comp F G n := by
  simp [comp, mul_sum, mul_assoc]

end ops

section classes
open H7
variable {p : ℕ} [hp : Fact p.Prime] [NeZero p]

def eb (r : Fin p) (k : ZMod p) : Fin p → ZMod p → ZMod p :=
  fun r' k' => if r' = r ∧ k' = k then 1 else 0

lemma cl_eb (r : Fin p) (k : ZMod p) (n : ℕ) : cl (eb r k) n = bas r k n := by
  unfold cl eb
  rw [sum_eq_single (r, k)]
  · simp
  · rintro ⟨r', k'⟩ _ h
    rw [if_neg]; · ring
    rintro ⟨h1, h2⟩; exact h (Prod.ext h1 h2)
  · intro h; exact absurd (mem_univ _) h

def phi (T : Fin p → ZMod p → Fin p → ZMod p → ZMod p) (c : Fin p → ZMod p → ZMod p) :
    Fin p → ZMod p → ZMod p :=
  fun r' k' => ∑ x : Fin p × ZMod p, c x.1 x.2 * T x.1 x.2 r' k'

lemma cl_phi (T : Fin p → ZMod p → Fin p → ZMod p → ZMod p) (c : Fin p → ZMod p → ZMod p) (n : ℕ) :
    cl (phi T c) n = ∑ x : Fin p × ZMod p, c x.1 x.2 * cl (T x.1 x.2) n := by
  simp only [cl, phi, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

lemma comp_cl_of (G : ℕ → ZMod p) (T : Fin p → ZMod p → Fin p → ZMod p → ZMod p) (N : ℕ)
    (h : ∀ (r : Fin p) (k : ZMod p), comp (bas r k) G N = cl (T r k) N) (c : Fin p → ZMod p → ZMod p) :
    comp (cl c) G N = cl (phi T c) N := by
  rw [cl_phi]
  have : cl c = fun n => ∑ x : Fin p × ZMod p, c x.1 x.2 * bas x.1 x.2 n := rfl
  rw [this, comp_sum]
  apply sum_congr rfl; intro x _
  rw [comp_smul, h]

lemma cl_zero (c : Fin p → ZMod p → ZMod p) : cl c 0 = ∑ k : ZMod p, c ⟨0, hp.out.pos⟩ k := by
  unfold cl
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single (⟨0, hp.out.pos⟩ : Fin p)]
  · apply sum_congr rfl; intro k _; simp [bas]
  · intro r _ hr
    apply sum_eq_zero; intro k _
    have : (r : ℕ) ≠ 0 := fun h => hr (Fin.ext h)
    simp [bas, Ne.symm this]
  · intro h; exact absurd (mem_univ _) h

theorem comp_cl (cB : Fin p → ZMod p → ZMod p) (T : Fin p → ZMod p → Fin p → ZMod p → ZMod p)
    (hbase : ∀ r k, cl (T r k) 0 = bas r k 0)
    (hstep : ∀ r k, cder (T r k) = cmul (cder cB) (phi T (cder (eb r k)))) :
    ∀ (n : ℕ) (r : Fin p) (k : ZMod p), comp (bas r k) (cl cB) n = cl (T r k) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r k
    cases n with
    | zero => rw [comp_zero, hbase]
    | succ n =>
      rw [comp_succ, cl_succ, hstep, ← prod_cl]
      apply sum_congr rfl; intro j hj
      rw [mem_range] at hj
      have e1 : (fun m => bas (r : ℕ) k (m + 1)) = cl (cder (eb r k)) := by
        funext m; rw [← cl_succ, cl_eb]
      rw [e1, comp_cl_of _ T (n - j) (fun r' k' => ih (n - j) (by omega) r' k'), ← cl_succ]

theorem ex_cl (f q : Fin p → ZMod p → ZMod p) (h0 : cl q 0 = 1)
    (hs : cder q = cmul (cder f) q) : ∀ n, ex (cl f) n = cl q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [ex, h0]
    | succ n =>
      rw [ex_succ, cl_succ, hs, ← prod_cl]
      apply sum_congr rfl; intro j hj
      rw [mem_range] at hj
      rw [ih (n - j) (by omega), ← cl_succ]

lemma bas_one_zero (n : ℕ) : bas 1 (0 : ZMod p) n = if n = 1 then 1 else 0 := by
  have h2 := two_le (p := p)
  unfold bas
  by_cases hn : n = 1
  · subst hn; rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; simp
  · rw [if_neg hn]
    split_ifs with h
    · have : n / p ≠ 0 := by
        intro h0
        have := Nat.div_add_mod n p
        rw [h0, h] at this; omega
      simp [zero_pow this]
    · rfl

lemma mulx (q : Fin p → ZMod p → ZMod p) (n : ℕ) :
    cl (cmul (eb ⟨1, two_le⟩ 0) q) (n + 1) = ((n + 1 : ℕ) : ZMod p) * cl q n := by
  rw [← prod_cl]
  rw [sum_eq_single 1]
  · rw [cl_eb]; simp only [Fin.val_mk]; rw [bas_one_zero]; simp
  · intro j _ hj
    rw [cl_eb]; simp only [Fin.val_mk]; rw [bas_one_zero, if_neg hj]; ring
  · intro h; exact absurd (mem_range.2 (by omega)) h

end classes

section final
open H7
variable {p : ℕ} [hp : Fact p.Prime] [NeZero p]

lemma iter_step (F : ℕ → ZMod p) (T : Fin p → ZMod p → Fin p → ZMod p → ZMod p)
    (hT : ∀ (n : ℕ) (r : Fin p) (k : ZMod p), comp (bas r k) F n = cl (T r k) n)
    (j : ℕ) (c : Fin p → ZMod p → ZMod p) (h : ∀ n, iter F j n = cl c n) :
    ∀ n, iter F (j + 1) n = cl (phi T c) n := by
  intro n
  rw [iter, show iter F j = cl c from funext h]
  exact comp_cl_of F T n (fun r k => hT n r k) c

theorem a_cast (cB c2 c3 c4 c5 q : Fin p → ZMod p → ZMod p)
    (T : Fin p → ZMod p → Fin p → ZMod p → ZMod p)
    (hbase : ∀ r k, cl (T r k) 0 = bas r k 0)
    (hstep : ∀ r k, cder (T r k) = cmul (cder cB) (phi T (cder (eb r k))))
    (h1 : phi T (eb ⟨1, two_le⟩ 0) = cB) (h2 : phi T cB = c2) (h3 : phi T c2 = c3)
    (h4 : phi T c3 = c4) (h5 : phi T c4 = c5)
    (hq0 : cl q 0 = 1) (hqs : cder q = cmul (cder c5) q)
    (hx : cmul (eb ⟨1, two_le⟩ 0) q = cB) (hB0 : cl cB 0 = 0) :
    ∀ n, ((a n : ℤ) : ZMod p) = cl cB n := by
  have hT := comp_cl cB T hbase hstep
  have i0 : ∀ n, iter (cl cB) 0 n = cl (eb ⟨1, two_le⟩ 0) n := by
    intro n; rw [cl_eb, bas_one_zero]; rfl
  have i1 := iter_step _ T hT 0 _ i0
  rw [h1] at i1
  have i2 := iter_step _ T hT 1 _ i1
  rw [h2] at i2
  have i3 := iter_step _ T hT 2 _ i2
  rw [h3] at i3
  have i4 := iter_step _ T hT 3 _ i3
  rw [h4] at i4
  have i5 := iter_step _ T hT 4 _ i4
  rw [h5] at i5
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [hB0, a]; simp
    | succ n =>
      rw [a]
      push_cast
      rw [cast_ex]
      rw [ex_local _ (iter (cl cB) 5) n ?_ n le_rfl]
      · rw [show iter (cl cB) 5 = cl c5 from funext i5, ex_cl c5 q hq0 hqs n, ← hx, mulx]
        push_cast; ring
      · intro m hm
        rw [cast_iter]
        apply iter_local _ _ n _ 5 m hm
        intro m' hm'
        simp only [dif_pos (show m' < n + 1 by omega)]
        exact ih m' (by omega)

end final

section concrete
open H7

def cB3 : Fin 3 → ZMod 3 → ZMod 3 := fun r k => eb 1 1 r k + eb 2 0 r k

def T3 (r : Fin 3) (k : ZMod 3) : Fin 3 → ZMod 3 → ZMod 3 := fun r' k' =>
  if r.val = 0 then (if r' = 0 ∧ k' = k then 1 else 0)
  else if r.val = 1 then (if r' = 1 ∧ k' = k + 1 then 1 else 0) + (if r' = 2 ∧ k' = k then 1 else 0)
  else (if r' = 2 ∧ k' = k + 2 then 1 else 0)

def tb3 (m : Fin 3 → Fin 3 → ZMod 3) : Fin 3 → ZMod 3 → ZMod 3 := fun r k => m r k

lemma mod3_cast : ∀ n, ((a n : ℤ) : ZMod 3) = cl cB3 n :=
  a_cast cB3 (tb3 ![![0,0,0],![0,0,1],![0,1,1]]) (tb3 ![![0,0,0],![1,0,0],![1,1,1]])
    (tb3 ![![0,0,0],![0,1,0],![2,1,1]]) (tb3 ![![0,0,0],![0,0,1],![1,2,2]])
    (tb3 ![![0,1,0],![1,0,0],![2,1,1]]) T3
    (by intro r k; rw [cl_zero]; revert r k; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by rw [cl_zero]; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [cl_zero]; decide +kernel)

def cB2 : Fin 2 → ZMod 2 → ZMod 2 := eb 1 1

def T2 (r : Fin 2) (k : ZMod 2) : Fin 2 → ZMod 2 → ZMod 2 := fun r' k' =>
  if r.val = 0 then (if r' = 0 ∧ k' = k then 1 else 0)
  else (if r' = 1 ∧ k' = k + 1 then 1 else 0)

def tb2 (m : Fin 2 → Fin 2 → ZMod 2) : Fin 2 → ZMod 2 → ZMod 2 := fun r k => m r k

lemma mod2_cast : ∀ n, ((a n : ℤ) : ZMod 2) = cl cB2 n :=
  a_cast cB2 (tb2 ![![0,0],![1,0]]) cB2 (tb2 ![![0,0],![1,0]]) cB2
    (tb2 ![![0,1],![1,0]]) T2
    (by intro r k; rw [cl_zero]; revert r k; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by rw [cl_zero]; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [cl_zero]; decide +kernel)

lemma cl_add {p : ℕ} [Fact p.Prime] [NeZero p] (c d : Fin p → ZMod p → ZMod p) (n : ℕ) :
    cl (fun r k => c r k + d r k) n = cl c n + cl d n := by
  simp [cl, add_mul, sum_add_distrib]

theorem part_ii : ∀ n : ℕ, 1 ≤ n → (Odd (a n) ↔ Odd n) := by
  intro n _
  rw [← ZMod.intCast_eq_one_iff_odd, mod2_cast, cB2, cl_eb, Nat.odd_iff]
  simp only [bas, Fin.val_one, Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem part_iii : ∀ n : ℕ, 3 ≤ n → a n ≡ (if n % 3 = 1 then 1 else 0) [ZMOD 3] := by
  intro n hn
  have key : ((a n : ℤ) : ZMod 3) = ((if n % 3 = 1 then 1 else 0 : ℤ) : ZMod 3) := by
    rw [mod3_cast, show cB3 = fun r k => eb 1 1 r k + eb 2 0 r k from rfl, cl_add, cl_eb, cl_eb]
    have h3 : n / 3 ≠ 0 := by omega
    simp only [bas]
    split_ifs with h1 h2 h3' <;> simp_all <;> omega
  exact (ZMod.intCast_eq_intCast_iff _ _ 3).1 key

end concrete

end OMA.A396805C2

namespace OMA.A396805C2.Five
open OMA.S_oeis_a396805_c2

-- Copied from upstream main proofs/oeis-a396805.lean (holoiii PR #156013), namespace renamed.

private def divided (k n : ℕ) : ZMod 5 :=
  (Nat.fast_choose n k : ZMod 5) * (k : ZMod 5) ^ (n - k)

/-- Each row lists the coefficients of a compositional iterate from degree
zero to degree 22. The five stored rows have a leading zero, omitted in decimal. -/
private def iterated : ℕ → ℕ → ZMod 5
  | 0,n => if n = 1 then 1 else 0
  | k+1,n =>
    let rows : Array ℕ := #[
      1234012340123401234012,1432020410413403002014,
      1103034040403102203014,1341044310121104121011,1000000000000000000003]
    ((rows[k]! / 10 ^ (22-n)) % 10 : ℕ)

private def exponential (n : ℕ) : ZMod 5 := if n = 22 then 4 else 1

theorem part_i : ¬ (∀ n : ℕ, 1 ≤ n → a n ≡ (n : ℤ) [ZMOD 5]) := by
  intro h
  have residue (n : ℕ) : (a n : ZMod 5) = (n : ZMod 5) := by
    cases n with
    | zero => rw [a]; decide
    | succ n => exact (ZMod.intCast_eq_intCast_iff ..).mpr (h _ (by omega))
  let G (i : ℕ) := if _ : i < 23 then a i else 0
  have hG (i) (hi : i < 23) : (G i : ZMod 5) = i := by simpa [G,hi] using residue i
  have D : ∀ k n : Fin 22, divided (k.val + 1) (n.val + 1) =
      ∑ j ∈ Finset.range (n.val + 1), (Nat.fast_choose n.val j : ZMod 5) * (j + 1) * divided k (n.val - j) := by
    decide +kernel
  have I : ∀ k : Fin 5, ∀ n : Fin 23,
      iterated (k.val + 1) n = ∑ j ∈ Finset.range (n.val + 1), iterated k j * divided j n := by
    decide +kernel
  have E : ∀ n : Fin 22, exponential (n.val + 1) =
      ∑ j : Fin (n.val + 1), (Nat.fast_choose n.val j.val : ZMod 5) *
        iterated 5 (j.val + 1) * exponential (n.val - j.val) := by decide +kernel
  have hd (k n : ℕ) (hk : k < 23) (hn : n < 23) :
      (egfDivPow G k n : ZMod 5) = divided k n := by
    induction k generalizing n with
    | zero => cases n <;> simp [egfDivPow,divided,← Nat.choose_eq_fast_choose]
    | succ k ih =>
      cases n with
      | zero => simp [egfDivPow,divided,← Nat.choose_eq_fast_choose]
      | succ n =>
        rw [egfDivPow,D ⟨k,by omega⟩ ⟨n,by omega⟩]
        push_cast
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        simp (disch := omega) only [hG,ih,Nat.choose_eq_fast_choose,Nat.cast_add,Nat.cast_one]
  have hi (k n : ℕ) (hk : k ≤ 5) (hn : n < 23) :
      (egfIter G k n : ZMod 5) = iterated k n := by
    induction k generalizing n with
    | zero => simp [egfIter,iterated]
    | succ k ih =>
      rw [egfIter,egfComp,I ⟨k,by omega⟩ ⟨n,hn⟩]
      push_cast
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp (disch := omega) only [ih,hd]
  have he (n : ℕ) (hn : n < 23) :
      (egfExp (egfIter G 5) n : ZMod 5) = exponential n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [egfExp]; decide
      | succ n =>
        rw [egfExp,E ⟨n,by omega⟩]
        push_cast
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp (disch := omega) only [hi,ih,Nat.choose_eq_fast_choose]
  have bad := residue 23
  rw [a] at bad
  push_cast at bad
  change (23 : ZMod 5) * (egfExp (egfIter G 5) 22 : ZMod 5) = 23 at bad
  rw [he 22 (by decide)] at bad
  exact absurd bad (by decide)

end OMA.A396805C2.Five

open OMA.A396805C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396805_c2.main :=
  ⟨OMA.A396805C2.Five.part_i, part_ii, part_iii⟩
