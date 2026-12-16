import OMAStatements.S_arxiv_1812_02032
import Mathlib

namespace W290

theorem digitEq (p r m s i : ℕ) (hp : 0 < p) (hi : i < r) :
    (p ^ r * m + s) / p ^ i % p = s / p ^ i % p := by
  have e1 : p ^ r * m + s = s + p ^ i * (p ^ (r - i) * m) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le]; ring
  rw [e1, Nat.add_mul_div_left _ _ (pow_pos hp i)]
  have e2 : p ^ (r - i) * m = p * (p ^ (r - i - 1) * m) := by
    rw [← mul_assoc, ← pow_succ']
    congr 2
    omega
  rw [e2, Nat.add_mul_mod_self_left]

theorem lucasZero (p r m k s t : ℕ) [hp : Fact p.Prime] (hs : s < p ^ r) (ht : t < p ^ r)
    (hst : s < t) : ((p ^ r * m + s).choose (p ^ r * k + t) : ZMod p) = 0 := by
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (p := p) (n := p ^ r * m + s)
    (k := p ^ r * k + t) r
  have h2 := Choose.choose_modEq_prod_range_choose (p := p) hs ht
  rw [Nat.choose_eq_zero_of_lt hst] at h2
  have e : ∏ i ∈ Finset.range r,
      ((((p ^ r * m + s) / p ^ i % p).choose ((p ^ r * k + t) / p ^ i % p) : ℕ) : ZMod p) =
      ∏ i ∈ Finset.range r, (((s / p ^ i % p).choose (t / p ^ i % p) : ℕ) : ZMod p) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [digitEq p r m s i hp.out.pos hi, digitEq p r k t i hp.out.pos hi]
  rw [← ZMod.intCast_eq_intCast_iff] at h1 h2
  push_cast at h1 h2
  rw [e] at h1
  rw [h1, ← h2, mul_zero]

theorem C0 (p r j m k : ℕ) [hp : Fact p.Prime] (hr : 1 ≤ r) (hj : j ≤ p ^ r - 2) (hm : m ≤ j)
    (hk : k ≤ j) (hmk : m ≠ k) :
    ((j + m * (p ^ r - 1)).choose (j + k * (p ^ r - 1)) : ZMod p) = 0 := by
  have hq : 2 ≤ p ^ r := by
    have := Nat.one_lt_pow (by omega : r ≠ 0) hp.out.one_lt
    omega
  obtain ⟨Q, hQ⟩ : ∃ Q, p ^ r = Q + 1 := ⟨p ^ r - 1, by omega⟩
  rw [hQ, Nat.add_sub_cancel]
  rcases lt_or_gt_of_ne hmk with h | h
  · rw [Nat.choose_eq_zero_of_lt]
    · simp
    · have : m * Q < k * Q := Nat.mul_lt_mul_of_pos_right h (by omega)
      omega
  · have e1 : j + m * Q = p ^ r * m + (j - m) := by
      rw [hQ]
      have : (Q + 1) * m = m * Q + m := by ring
      omega
    have e2 : j + k * Q = p ^ r * k + (j - k) := by
      rw [hQ]
      have : (Q + 1) * k = k * Q + k := by ring
      omega
    rw [e1, e2]
    exact lucasZero p r m k (j - m) (j - k) (by omega) (by omega) (by omega)

end W290

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_02032.main := by
  intro p r j n hp hr hj hn
  have := Fact.mk hp
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  simp only [OMA.S_arxiv_1812_02032.M, Matrix.of_apply]
  split_ifs with hab h2 h2
  · subst hab
    have e : n - (a.val + 1) = a.val := by omega
    rw [e, Nat.choose_self]
    simp
  · subst hab
    rw [W290.C0 p r j (n - (a.val + 1)) a.val hr hj (by omega) (by omega) (by omega)]
    simp
  · have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have e1 : n - (a.val + 1) = b.val := by omega
    have e2 : n - (b.val + 1) = a.val := by omega
    rw [e1, e2, Nat.choose_self, W290.C0 p r j b.val a.val hr hj (by omega) (by omega) (by omega)]
    simp [pow_succ]
  · have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rw [W290.C0 p r j (n - (a.val + 1)) (n - (b.val + 1)) hr hj (by omega) (by omega) (by omega),
      W290.C0 p r j (n - (a.val + 1)) b.val hr hj (by omega) (by omega) (by omega)]
    simp
