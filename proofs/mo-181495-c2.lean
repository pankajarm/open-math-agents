import OMAStatements.S_mo_181495_c2
import Mathlib

namespace P181495
open OMA.S_mo_181495_c2

private lemma mem (p : ℕ) (z : ℤ × ℤ) : z ∈ marked p ↔ z.1 ^ 2 + z.2 ^ 2 = p := by
  unfold marked
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have key : ∀ x y : ℤ, x ^ 2 + y ^ 2 = p → -(p : ℤ) ≤ x ∧ x ≤ p := by
    intro x y h
    have h1 : |x| ≤ x ^ 2 := by
      rw [← sq_abs]
      rcases (abs_nonneg x).eq_or_lt with h0 | h0
      · rw [← h0]; norm_num
      · nlinarith
    have : |x| ≤ p := by nlinarith [sq_nonneg y]
    exact abs_le.1 this
  exact ⟨key _ _ h, key z.2 z.1 (by linarith)⟩

private lemma nondeg {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) {x y : ℤ}
    (h : x ^ 2 + y ^ 2 = p) : x ≠ 0 ∧ y ≠ 0 ∧ |x| ≠ |y| := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have sq : ∀ x : ℤ, x ^ 2 ≠ p := fun x hx => by
    have := hp'.irreducible.not_isSquare
    exact this ⟨x, by rw [← hx]; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact sq y (by linarith)
  · rintro rfl; exact sq x (by linarith)
  · intro hxy
    have : x ^ 2 = y ^ 2 := by rw [← sq_abs x, ← sq_abs y, hxy]
    omega

private lemma uniq {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (hb : 0 < b) (hba : b < a) (hd : 0 < d)
    (hdc : d < c) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p) : a = c ∧ b = d := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hdiv : (p : ℤ) ∣ (a * c - b * d) * (a * c + b * d) := by
    refine ⟨a ^ 2 - d ^ 2, ?_⟩
    linear_combination (a^2) * h2 - (d ^ 2) * h1
  have e1 : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
    rw [sq (p : ℤ)]; nth_rewrite 1 [← h1]; rw [← h2]; ring
  have e2 : (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (p : ℤ) ^ 2 := by
    rw [sq (p : ℤ)]; nth_rewrite 1 [← h1]; rw [← h2]; ring
  have ha : 0 < a := hb.trans hba
  have hc : 0 < c := hd.trans hdc
  have pac : 0 < a * c := mul_pos ha hc
  have pbd : 0 < b * d := mul_pos hb hd
  have pad : 0 < a * d := mul_pos ha hd
  have pbc : 0 < b * c := mul_pos hb hc
  have lt : b * d < a * c := by nlinarith
  rcases hp'.dvd_or_dvd hdiv with h | h
  · have h3 := pow_le_pow_left₀ hp0.le (Int.le_of_dvd (by linarith) h) 2
    have h5 : 0 < (a * d + b * c) ^ 2 := pow_pos (by linarith) 2
    linarith
  · have h3 := Int.le_of_dvd (by linarith) h
    have h4 : a * d - b * c = 0 := by
      have : (a * d - b * c) ^ 2 ≤ 0 := by linarith [pow_le_pow_left₀ hp0.le h3 2]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    have h5 : a * c + b * d = p := by
      refine le_antisymm ((pow_le_pow_iff_left₀ (by linarith) hp0.le two_ne_zero).1 ?_) h3
      linarith [sq_nonneg (a * d - b * c)]
    have h6 : a * p = c * p := by
      linear_combination (-a) * h5 + c * h1 + b * h4
    have h7 := mul_right_cancel₀ hp0.ne' h6
    refine ⟨h7, ?_⟩
    subst h7
    have : a * (d - b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith

private lemma exi {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) :
    ∃ a b : ℤ, 0 < b ∧ b < a ∧ a ^ 2 + b ^ 2 = p := by
  have := Fact.mk hp
  obtain ⟨m, n, h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have h' : (m : ℤ) ^ 2 + (n : ℤ) ^ 2 = p := by exact_mod_cast h
  obtain ⟨h1, h2, h3⟩ := nondeg hp h4 h'
  rw [Nat.abs_cast, Nat.abs_cast] at h3
  rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact ⟨n, m, by omega, h3, by linarith⟩
  · exact ⟨m, n, by omega, h3, h'⟩

private lemma marked_eq {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) {a b : ℤ} (hb : 0 < b)
    (hba : b < a) (h : a ^ 2 + b ^ 2 = p) :
    marked p = {(a, b), (-b, a), (-a, -b), (b, -a), (a, -b), (b, a), (-a, b), (-b, -a)} := by
  ext ⟨x, y⟩
  rw [mem]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · intro hxy
    obtain ⟨h1, h2, h3⟩ := nondeg hp h4 hxy
    have h5 : |x| ^ 2 + |y| ^ 2 = p := by rw [sq_abs, sq_abs]; exact hxy
    have hx := abs_pos.2 h1
    have hy := abs_pos.2 h2
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · obtain ⟨e1, e2⟩ := uniq hp hb hba hx h3 h (by linarith)
      rcases abs_choice x with e | e <;> rcases abs_choice y with e' | e' <;> omega
    · obtain ⟨e1, e2⟩ := uniq hp hb hba hy h3 h h5
      rcases abs_choice x with e | e <;> rcases abs_choice y with e' | e' <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩) <;> linarith

private lemma powsum {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) {a b : ℤ} (hb : 0 < b)
    (hba : b < a) (h : a ^ 2 + b ^ 2 = p) (k : ℕ) :
    ∑ z ∈ marked p, ((z.1 : ℂ) + z.2 * Complex.I) ^ k =
      (1 + Complex.I ^ k + (-1) ^ k + (-Complex.I) ^ k) *
        (((a : ℂ) + b * Complex.I) ^ k + ((a : ℂ) - b * Complex.I) ^ k) := by
  rw [marked_eq hp h4 hb hba h]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton]
  push_cast
  have hI := Complex.I_mul_I
  have e1 : (-(b : ℂ) + a * Complex.I) = Complex.I * (a + b * Complex.I) := by
    linear_combination (-(b : ℂ)) * hI
  have e2 : (-(a : ℂ) + -b * Complex.I) = -1 * (a + b * Complex.I) := by ring
  have e3 : ((b : ℂ) + -a * Complex.I) = -Complex.I * (a + b * Complex.I) := by
    linear_combination (b : ℂ) * hI
  have e4 : ((a : ℂ) + -b * Complex.I) = a - b * Complex.I := by ring
  have e5 : ((b : ℂ) + a * Complex.I) = Complex.I * (a - b * Complex.I) := by
    linear_combination (b : ℂ) * hI
  have e6 : (-(a : ℂ) + b * Complex.I) = -1 * (a - b * Complex.I) := by ring
  have e7 : (-(b : ℂ) + -a * Complex.I) = -Complex.I * (a - b * Complex.I) := by
    linear_combination (-(b : ℂ)) * hI
  rw [e1, e2, e3, e4, e5, e6, e7, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
  ring

private lemma isum (k : ℕ) : (1 + Complex.I ^ k + (-1) ^ k + (-Complex.I) ^ k : ℂ)
    = if 4 ∣ k then 4 else 0 := by
  have hI := Complex.I_sq
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have h4' : (-Complex.I) ^ 4 = 1 := by rw [neg_pow]; norm_num
  have h1 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ k = 4 * m + r :=
    ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, h4, h4', h1]
  simp only [one_pow, one_mul]
  interval_cases r
  · rw [if_pos (by omega)]; norm_num
  · rw [if_neg (by omega)]; ring
  · rw [if_neg (by omega)]; linear_combination 2 * hI
  · rw [if_neg (by omega)]; ring

end P181495

theorem OMA.solution : type_of% @OMA.S_mo_181495_c2.main := by
  open OMA.S_mo_181495_c2 P181495 in
  intro p hp h4
  obtain ⟨a, b, hb, hba, h⟩ := exi hp h4
  refine ⟨mem p, ?_, fun z hz => nondeg hp h4 ((mem p z).1 hz), a, b, hb, hba, (mem p _).2 h, ?_⟩
  · intro s hs t ht
    have hs1 : s = 1 ∨ s = -1 := by simpa using hs
    have ht1 : t = 1 ∨ t = -1 := by simpa using ht
    have hs2 : s * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have ht2 : t * t = 1 := by rcases ht1 with rfl | rfl <;> norm_num
    have hs3 : ∀ u, s * (s * u) = u := fun u => by rw [← mul_assoc, hs2, one_mul]
    have ht3 : ∀ u, t * (t * u) = u := fun u => by rw [← mul_assoc, ht2, one_mul]
    constructor
    · refine ⟨(s * a, t * b), ⟨(mem p _).2 ?_, ?_, ?_⟩, ?_⟩
      · show (s * a) ^ 2 + (t * b) ^ 2 = p
        linear_combination h + a ^ 2 * hs2 + b ^ 2 * ht2
      · show 0 < t * (t * b)
        rw [ht3]; exact hb
      · show t * (t * b) < s * (s * a)
        rw [ht3, hs3]; exact hba
      · rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
        rw [mem] at h1
        simp only at h1 h2 h3
        obtain ⟨e1, e2⟩ := uniq hp hb hba h2 h3 h
          (by linear_combination h1 + x ^ 2 * hs2 + y ^ 2 * ht2)
        rw [e1, e2, ht3, hs3]
    · refine ⟨(s * b, t * a), ⟨(mem p _).2 ?_, ?_, ?_⟩, ?_⟩
      · show (s * b) ^ 2 + (t * a) ^ 2 = p
        linear_combination h + b ^ 2 * hs2 + a ^ 2 * ht2
      · show 0 < s * (s * b)
        rw [hs3]; exact hb
      · show s * (s * b) < t * (t * a)
        rw [ht3, hs3]; exact hba
      · rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
        rw [mem] at h1
        simp only at h1 h2 h3
        obtain ⟨e1, e2⟩ := uniq hp hb hba h2 h3 h
          (by linear_combination h1 + x ^ 2 * hs2 + y ^ 2 * ht2)
        rw [e1, e2, ht3, hs3]
  · intro k
    rw [powsum hp h4 hb hba h, isum]
    split_ifs
    · have : ((a : ℂ) - b * Complex.I) ^ k = (starRingEnd ℂ) (((a : ℂ) + b * Complex.I) ^ k) := by
        rw [map_pow]; congr 1; simp [sub_eq_add_neg]
      rw [this, Complex.add_conj]
      push_cast; ring
    · simp
