import OMAStatements.S_mo_393308
import Mathlib

namespace OMA.W289
open OMA.S_mo_393308 Finset PowerSeries
noncomputable section

theorem c1 : mobius * (1 - X) = X := by
  unfold mobius
  rw [mul_assoc, show (1 - X : PowerSeries ℚ) = (invOneSubPow ℚ 1).inv by
    rw [invOneSubPow_inv_eq_one_sub_pow, pow_one], Units.val_inv, mul_one]

theorem c2 (r j : ℕ) (hr : 0 < r) : coeff j (mobius ^ r) =
    if r ≤ j then ((j - 1).choose (r - 1) : ℚ) else 0 := by
  unfold mobius
  have hu : (invOneSubPow ℚ 1) ^ r = invOneSubPow ℚ r := by
    rw [invOneSubPow_eq_inv_one_sub_pow, invOneSubPow_eq_inv_one_sub_pow, pow_one]
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hu, coeff_X_pow_mul',
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hr, coeff_mk]
  split_ifs with h
  · congr 2; omega
  · rfl

theorem c3 (n d : ℕ) (f : Profile n) (g : Profile (n + d)) :
    projection (transform d f) g =
        (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
          weight p a * g (shape p a) * density (shape p a)) / hall g g := by
  unfold projection
  congr 1
  unfold hall transform density
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_ite, ite_mul, mul_assoc]

theorem prod_inv (ι : Type) (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (invOneSubPow ℚ (f i)) = invOneSubPow ℚ (∑ i ∈ s, f i) := by
  simp_rw [invOneSubPow_eq_inv_one_sub_pow]
  rw [Finset.prod_pow_eq_pow_sum]

theorem sum_parts {n : ℕ} (p : Nat.Partition n) : ∑ i, part p i = n := by
  rw [← List.sum_ofFn]
  change (List.ofFn p.parts.toList.get).sum = n
  rw [List.ofFn_get, ← Multiset.sum_coe, Multiset.coe_toList, p.parts_sum]

theorem part_pos {n : ℕ} (p : Nat.Partition n) (i : Idx p) : 0 < part p i :=
  p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))

theorem sum_weight {n : ℕ} (hn : 0 < n) (d : ℕ) (p : Nat.Partition n) :
    ∑ a : Alloc p d, weight p a = ((n + d - 1).choose (n - 1) : ℚ) := by
  classical
  unfold weight
  rw [Finset.sum_coe_sort (allocations p d)
    (fun a => ∏ i, (((part p i - 1 + a i).choose (part p i - 1) : ℕ) : ℚ))]
  have : ∀ a : Idx p →₀ ℕ, ∏ i, (((part p i - 1 + a i).choose (part p i - 1) : ℕ) : ℚ) =
      ∏ i ∈ univ, coeff (a i) (invOneSubPow ℚ (part p i)).val := by
    intro a
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ (part_pos p i), coeff_mk]
  simp_rw [this]
  unfold allocations
  rw [← coeff_prod, ← Units.coe_prod, prod_inv, sum_parts,
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hn, coeff_mk]
  congr 2; omega

theorem card_shape {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) :
    (shape p a).parts.card = p.parts.card := by
  simp [shape]

theorem factor_zero (r : ℕ) : factor r 0 = 1 := by simp [factor]

theorem factor_succ (r a : ℕ) : factor r (a + 1) = factor r a * (r * (a + 1)) := by
  simp [factor, pow_succ, Nat.factorial_succ]; ring

theorem factor_pos (r a : ℕ) (hr : 0 < r) : 0 < factor r a := by
  unfold factor; positivity

theorem z_pos (N : ℕ) (s : Multiset ℕ) : 0 < z N s := by
  unfold z
  exact Finset.prod_pos fun r hr => factor_pos r _ (by simp at hr; omega)

theorem z_mono (N M : ℕ) (h : N ≤ M) (s : Multiset ℕ) (hs : ∀ x ∈ s, x ≤ N) :
    z M s = z N s := by
  unfold z
  symm
  apply Finset.prod_subset (Finset.Icc_subset_Icc_right h)
  · intro r hr' hr
    have : s.count r = 0 := by
      rw [Multiset.count_eq_zero]
      intro hm; have := hs r hm; simp at hr hr'; have := hr hr'.1; omega
    rw [this, factor_zero]

theorem z_cons (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (s : Multiset ℕ) :
    z N (k ::ₘ s) = z N s * (k * (s.count k + 1)) := by
  classical
  unfold z
  have hmem : k ∈ Icc 1 N := by simp; omega
  rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
  have : ∀ r ∈ (Icc 1 N).erase k, factor r ((k ::ₘ s).count r) = factor r (s.count r) := by
    intro r hr
    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hr)]
  rw [Finset.prod_congr rfl this, Multiset.count_cons_self, factor_succ]
  ring

/-- the partition `k :: p'` -/
def consP {n : ℕ} (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) (p : Nat.Partition (n - k)) :
    Nat.Partition n where
  parts := k ::ₘ p.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with h | h
    · omega
    · exact p.parts_pos h
  parts_sum := by
    rw [Multiset.sum_cons, p.parts_sum]; omega

def G (t : ℚ) (n : ℕ) : ℚ := ∑ p : Nat.Partition n, t ^ p.parts.card / z n p.parts

theorem le_of_mem_parts {n : ℕ} (p : Nat.Partition n) (x : ℕ) (hx : x ∈ p.parts) : x ≤ n := by
  rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hx

theorem n_eq_sum {n : ℕ} (p : Nat.Partition n) :
    (n : ℚ) = ∑ k ∈ Icc 1 n, (k : ℚ) * p.parts.count k := by
  classical
  have h1 : (n : ℚ) = ∑ k ∈ p.parts.toFinset, (p.parts.count k : ℚ) * k := by
    have hs := p.parts_sum
    rw [Finset.sum_multiset_count] at hs
    have hq : ((∑ m ∈ p.parts.toFinset, Multiset.count m p.parts • m : ℕ) : ℚ) = n := by
      exact_mod_cast hs
    rw [← hq]; push_cast; simp
  rw [h1]
  rw [Finset.sum_subset (s₁ := p.parts.toFinset) (s₂ := Icc 1 n)]
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · intro k hk
    have := Multiset.mem_toFinset.mp hk
    have := p.parts_pos this
    have := le_of_mem_parts p k (Multiset.mem_toFinset.mp hk)
    simp; omega
  · intro k _ hk
    simp [Multiset.count_eq_zero.mpr (fun h => hk (Multiset.mem_toFinset.mpr h))]

theorem fixed_k (t : ℚ) (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ p : Nat.Partition n, (k : ℚ) * p.parts.count k * (t ^ p.parts.card / z n p.parts) =
      t * G t (n - k) := by
  classical
  unfold G
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun p' _ _ => consP k (by omega) hkn p') (by simp) ?_ ?_ ?_
  · intro a _ _ b _ _ h
    have := congrArg Nat.Partition.parts h
    simp [consP] at this
    exact Nat.Partition.ext this
  · intro p _ hp
    have hkp : k ∈ p.parts := by
      by_contra hc
      apply hp
      simp [Multiset.count_eq_zero.mpr hc]
    refine ⟨⟨p.parts.erase k, fun hi => p.parts_pos (Multiset.mem_of_mem_erase hi), ?_⟩,
      Finset.mem_univ _, ?_, ?_⟩
    · have := Multiset.sum_erase hkp
      rw [p.parts_sum] at this
      omega
    · intro h0
      apply hp
      have hz := z_pos (n - k) (p.parts.erase k)
      have ht : t = 0 := by
        by_contra ht
        exact absurd h0 (mul_ne_zero ht (div_ne_zero (pow_ne_zero _ ht) hz.ne'))
      subst ht
      have : p.parts.card ≠ 0 := (Multiset.card_pos_iff_exists_mem.mpr ⟨k, hkp⟩).ne'
      simp [zero_pow this]
    · apply Nat.Partition.ext
      simp [consP, Multiset.cons_erase hkp]
  · intro p' _ _
    have hle : ∀ x ∈ p'.parts, x ≤ n - k := le_of_mem_parts p'
    simp only [consP]
    rw [z_cons n k hk hkn, Multiset.card_cons, Multiset.count_cons_self,
      z_mono (n - k) n (by omega) _ hle]
    have := z_pos (n - k) p'.parts
    have : (0 : ℚ) < k := by exact_mod_cast hk
    push_cast
    field_simp
    ring

theorem G_rec (t : ℚ) (n : ℕ) : (n : ℚ) * G t n = t * ∑ j ∈ range n, G t j := by
  have e1 : (n : ℚ) * G t n = ∑ k ∈ Icc 1 n, ∑ p : Nat.Partition n,
      (k : ℚ) * p.parts.count k * (t ^ p.parts.card / z n p.parts) := by
    unfold G
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [n_eq_sum p, Finset.sum_mul]
  rw [e1, Finset.sum_congr rfl (fun k hk => fixed_k t n k (by simp at hk; omega)
    (by simp at hk; omega)), ← Finset.mul_sum]
  congr 1
  apply Finset.sum_nbij' (fun k => n - k) (fun j => n - j)
  · intro a ha; simp at ha ⊢; omega
  · intro a ha; simp at ha ⊢; omega
  · intro a ha; simp at ha ⊢; omega
  · intro a ha; simp at ha ⊢; omega
  · intro a _; rfl

theorem R_sum (t : ℚ) (n : ℕ) : t * ∑ j ∈ range n, (∏ i ∈ range j, (t + i)) / j.factorial =
    n * ((∏ i ∈ range n, (t + i)) / n.factorial) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    have := Nat.factorial_pos n
    field_simp
    ring

theorem G_zero (t : ℚ) : G t 0 = 1 := by
  unfold G
  rw [Fintype.sum_unique]
  simp [z]

theorem G_closed (t : ℚ) (n : ℕ) : G t n = (∏ i ∈ range n, (t + i)) / n.factorial := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [G_zero]
    · have h := G_rec t (n + 1)
      rw [Finset.sum_congr rfl (fun j hj => ih j (by simp at hj; omega)), R_sum] at h
      exact mul_left_cancel₀ (by positivity) h

theorem prod_half (n : ℕ) : (∏ i ∈ range n, ((1 / 2 : ℚ) + i)) * 2 ^ n =
    ((2 * n - 1).doubleFactorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    have e : ((2 * (n + 1) - 1).doubleFactorial : ℚ) = (2 * n + 1) * (2 * n - 1).doubleFactorial := by
      rcases n with _ | m
      · simp
      · rw [show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        push_cast; ring
    rw [e, ← ih]
    ring

theorem prod_two (n : ℕ) : (∏ i ∈ range n, ((2 : ℚ) + i)) = ((n + 1).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (n + 1)]
    push_cast; ring

theorem srow (n : ℕ) : ∑ p : Nat.Partition n, row n p = ((2 * n - 1).doubleFactorial : ℚ) := by
  have : ∑ p : Nat.Partition n, row n p = rowScale n * G (1 / 2) n := by
    unfold G row
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := z_pos n p.parts
    field_simp
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [this, G_closed, ← prod_half]
  unfold rowScale
  have := Nat.factorial_pos n
  field_simp

theorem G_two (n : ℕ) : G 2 n = n + 1 := by
  rw [G_closed, prod_two, Nat.factorial_succ]
  have := Nat.factorial_pos n
  push_cast
  field_simp

theorem hrd (m : ℕ) (q : Nat.Partition m) : row m q * density q = rowScale m := by
  unfold row density
  have := z_pos m q.parts
  field_simp

theorem hcd (m : ℕ) (q : Nat.Partition m) :
    col m q * density q = (-1) ^ (m + q.parts.card) * m.factorial * 2 ^ q.parts.card := by
  unfold col density
  have := z_pos m q.parts
  field_simp

theorem sign_sq (a b c : ℕ) : ((-1 : ℚ)) ^ (a + c) * (-1) ^ (b + c) = (-1) ^ (a + b) := by
  rw [← pow_add, show a + c + (b + c) = (a + b) + 2 * c by ring, pow_add, pow_mul]
  simp

theorem c4 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (row n)) (row (n + d)) =
        ((n + d - 1).choose (n - 1) : ℚ) * Nat.doubleFactorial (2 * n - 1) /
          Nat.doubleFactorial (2 * (n + d) - 1) := by
  rw [c3]
  have hnum : ∑ p : Nat.Partition n, row n p * ∑ a : Alloc p d,
      weight p a * row (n + d) (shape p a) * density (shape p a) =
      (∑ p : Nat.Partition n, row n p) * (((n + d - 1).choose (n - 1) : ℚ) * rowScale (n + d)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← sum_weight hn d p, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, hrd]
  have hden : hall (row (n + d)) (row (n + d)) =
      rowScale (n + d) * ∑ q : Nat.Partition (n + d), row (n + d) q := by
    unfold hall
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := hrd (n + d) q
    unfold density at this
    rw [mul_assoc, this, mul_comm]
  rw [hnum, hden, srow, srow]
  have h1 : (0 : ℚ) < rowScale (n + d) := by unfold rowScale; positivity
  have h2 : (0 : ℚ) < ((2 * (n + d) - 1).doubleFactorial : ℚ) := by
    exact_mod_cast Nat.doubleFactorial_pos _
  field_simp

theorem c5 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (col n)) (col (n + d)) =
        (-1:ℚ)^(n+(n+d)) * ((n+d-1).choose (n-1) : ℚ) * (n+1).factorial /
          (n+d+1).factorial := by
  rw [c3]
  have hnum : ∑ p : Nat.Partition n, col n p * ∑ a : Alloc p d,
      weight p a * col (n + d) (shape p a) * density (shape p a) =
      ((n + d - 1).choose (n - 1) : ℚ) * (-1) ^ (n + (n + d)) * n.factorial *
        (n + d).factorial * G 2 n := by
    unfold G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : ∑ a : Alloc p d, weight p a * col (n + d) (shape p a) * density (shape p a) =
        ((n + d - 1).choose (n - 1) : ℚ) * ((-1) ^ (n + d + p.parts.card) *
          (n + d).factorial * 2 ^ p.parts.card) := by
      rw [← sum_weight hn d p, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, hcd, card_shape]
    rw [e]
    unfold col
    have := z_pos n p.parts
    have hs := sign_sq n (n + d) p.parts.card
    linear_combination (↑((n + d - 1).choose (n - 1)) * ↑(n + d).factorial * ↑n.factorial *
      (2 ^ p.parts.card / z n p.parts) : ℚ) * hs
  have hden : hall (col (n + d)) (col (n + d)) = ((n + d).factorial : ℚ) ^ 2 * G 2 (n + d) := by
    unfold hall G
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := hcd (n + d) q
    unfold density at this
    rw [mul_assoc, this]
    unfold col
    have := z_pos (n + d) q.parts
    have hs : ((-1 : ℚ)) ^ (n + d + q.parts.card) * (-1) ^ (n + d + q.parts.card) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (↑(n + d).factorial ^ 2 * (2 ^ q.parts.card / z (n + d) q.parts) : ℚ) * hs
  rw [hnum, hden, G_two, G_two, Nat.factorial_succ n, Nat.factorial_succ (n + d)]
  have := Nat.factorial_pos n
  have := Nat.factorial_pos (n + d)
  push_cast
  field_simp

end
end OMA.W289

theorem OMA.solution : type_of% @OMA.S_mo_393308.main :=
  ⟨OMA.W289.c1, OMA.W289.c2, OMA.W289.c3, OMA.W289.c4, OMA.W289.c5⟩
