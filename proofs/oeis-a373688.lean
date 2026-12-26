import OMAStatements.S_oeis_a373688
import Mathlib

namespace OMA_H_O
open OMA.S_oeis_a373688

lemma bits (k : ℕ) : ∀ t < 2^k, ∃ S ⊆ Finset.range k, ∑ i ∈ S, 2^i = t := by
  induction k with
  | zero => intro t ht; exact ⟨∅, by simp, by simp at ht ⊢; omega⟩
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht
    by_cases h : t < 2^k
    · obtain ⟨S, hS, h2⟩ := ih t h
      exact ⟨S, hS.trans (Finset.range_mono (by omega)), h2⟩
    · obtain ⟨S, hS, h2⟩ := ih (t - 2^k) (by omega)
      have hk : k ∉ S := fun h => by simpa using hS h
      refine ⟨insert k S, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · simp
        · have := Finset.mem_range.1 (hS hi)
          exact Finset.mem_range.2 (by omega)
      · rw [Finset.sum_insert hk, h2]; omega

lemma prac_odd (k m : ℕ) (hm : m % 2 = 1) (h : m < 2^(k+1)) : IsPractical (2^k*m) := by
  have hpos : 0 < 2^k := by positivity
  have hne : 2^k*m ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine ⟨Nat.pos_of_ne_zero hne, ?_⟩
  intro t ht htl
  by_cases h1 : m = 1
  · subst h1
    obtain ⟨S, hS, h2⟩ := bits (k+1) t (by rw [pow_succ]; omega)
    refine ⟨S.image (fun i => 2^i), ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
      have := Finset.mem_range.1 (hS hi)
      exact Nat.mem_divisors.2 ⟨by rw [mul_one]; exact pow_dvd_pow 2 (by omega), hne⟩
    · rw [Finset.sum_image]
      · exact h2
      · intro a _ b _ hab
        exact Nat.pow_right_injective (le_refl 2) hab
  · have hmp : 0 < m := by omega
    have hq : t / m < 2^(k+1) := by
      have : t / m ≤ 2^k := Nat.div_le_of_le_mul (by rw [mul_comm]; exact htl)
      rw [pow_succ]; omega
    obtain ⟨S, hS, h2⟩ := bits (k+1) (t % m) ((Nat.mod_lt _ hmp).trans h)
    obtain ⟨R, hR, h3⟩ := bits (k+1) (t / m) hq
    refine ⟨S.image (fun i => 2^i) ∪ R.image (fun i => m * 2^i), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.1 hd with hd | hd
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
        have := Finset.mem_range.1 (hS hi)
        exact Nat.mem_divisors.2 ⟨(pow_dvd_pow 2 (by omega)).mul_right m, hne⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
        have := Finset.mem_range.1 (hR hi)
        refine Nat.mem_divisors.2 ⟨?_, hne⟩
        rw [mul_comm]
        exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) m
    · rw [Finset.sum_union, Finset.sum_image, Finset.sum_image, ← Finset.mul_sum, h2, h3]
      · exact Nat.mod_add_div t m
      · intro a _ b _ hab
        exact Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left hmp hab)
      · intro a _ b _ hab
        exact Nat.pow_right_injective (le_refl 2) hab
      · rw [Finset.disjoint_left]
        intro d hd he
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 he
        have hdv : m ∣ 2^i := ⟨2^j, hij.symm⟩
        obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdv
        rcases l with _ | l
        · simp at hl; exact h1 hl
        · rw [pow_succ] at hl; omega

lemma prac (m : ℕ) : ∀ k, 0 < m → m < 2^(k+1) → IsPractical (2^k*m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k h0 h
    by_cases hm : m % 2 = 1
    · exact prac_odd k m hm h
    · have h2 : 2^k*m = 2^(k+1)*(m/2) := by
        have : m = 2*(m/2) := by omega
        rw [pow_succ, mul_assoc, ← this]
      rw [h2]
      exact ih (m/2) (by omega) (k+1) (by omega) (by rw [pow_succ]; omega)

lemma sq (a : ℕ) (ha : a % 8 = 1) (j : ℕ) :
    ∃ v : ℕ, v % 2 = 1 ∧ v ≤ 2^(j+1) ∧ ∃ c : ℤ, (a:ℤ) - v^2 = 2^(j+3) * c := by
  induction j with
  | zero => exact ⟨1, rfl, by norm_num, ((a/8 : ℕ) : ℤ), by push_cast; omega⟩
  | succ j ih =>
    obtain ⟨v, hv, hl, c, hc⟩ := ih
    rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
    · exact ⟨v, hv, hl.trans (Nat.pow_le_pow_right (by norm_num) (by omega)), d, by rw [hc]; ring⟩
    · have h4 : 2^(j+1+1) = 2 * 2^(j+1) := by ring
      obtain ⟨e, he⟩ : ∃ e, v = 2*e+1 := ⟨v/2, by omega⟩
      refine ⟨2^(j+1+1) - v, by omega, by omega, d + e + 1 - 2^j, ?_⟩
      rw [Nat.cast_sub (by omega)]
      subst he
      push_cast at hc ⊢
      linear_combination hc

lemma hx (x : ℕ) : ((hexagonal x : ℕ) : ℤ) = 2*(x:ℤ)^2 - x := by
  unfold hexagonal
  rcases x with _ | x
  · simp
  · have : 2*(x+1)-1 = 2*x+1 := by omega
    rw [this]; push_cast; ring

lemma fin (n x y k : ℕ) (c : ℤ) (h : (n:ℤ) = 2^k * c + (2*(x:ℤ)^2-x) + (2*(y:ℤ)^2-y))
    (h0 : 0 < c) (h1 : c < 2^(k+1)) : ∃ p x y : ℕ, IsPractical p ∧
      n = p + hexagonal x + hexagonal y := by
  lift c to ℕ using h0.le
  refine ⟨2^k*c, x, y, prac c k (by exact_mod_cast h0) (by exact_mod_cast h1), ?_⟩
  zify
  rw [hx, hx, h]

def good (p : ℕ) : Bool := Nat.blt 0 p && Nat.blt p (2 * (Nat.gcd p 4096 * Nat.gcd p 4096))
def chk (n : ℕ) : Bool := (List.range 50).any fun y => (List.range 50).any fun x =>
  good (n - (x*(2*x-1) + y*(2*y-1)))

lemma small : (List.range 4928).all (fun n => chk (n+1)) = true := by decide +kernel

lemma good_prac (p : ℕ) (h : good p = true) : IsPractical p := by
  unfold good at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h0, h1⟩ := h
  have : Nat.gcd p 4096 ∣ 2^12 := Nat.gcd_dvd_right p 4096
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
  rw [hk] at h1
  obtain ⟨m, hm⟩ : 2^k ∣ p := hk ▸ Nat.gcd_dvd_left p 4096
  rw [hm]
  apply prac
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  · rw [hm] at h1
    have : 2^k*m < 2^k*(2^(k+1)) := by rw [pow_succ]; linarith
    exact Nat.lt_of_mul_lt_mul_left this

lemma s0ex : ∀ r < 16, ∃ s < 16, (r + s) % 16 = (2*s*s + 2) % 16 := by decide

set_option maxHeartbeats 1000000 in
lemma big (n i : ℕ) (hi : 3 ≤ i) (hl : 77 * 4^i ≤ n) (hu : n < 308*4^i) :
    ∃ p x y : ℕ, IsPractical p ∧ n = p + hexagonal x + hexagonal y := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l+3 := ⟨i-3, by omega⟩
  have hQ : 1 ≤ 2^l := Nat.one_le_two_pow
  have h4 : 4^(l+3) = 64*(2^l*2^l) := by
    rw [pow_add, ← mul_pow]; norm_num; ring
  rw [h4] at hl hu
  rcases Nat.even_or_odd' n with ⟨N, rfl | rfl⟩
  · obtain ⟨s0, hs0, hs⟩ := s0ex (N%16) (Nat.mod_lt _ (by norm_num))
    obtain ⟨a, ha, haN⟩ : ∃ a, a % 8 = 1 ∧ N + (16*2^l+s0) = 2*(16*2^l+s0)^2 + 2*a := by
      have e : 2*(16*2^l+s0)^2 = 512*(2^l*2^l) + 64*(2^l*s0) + 2*s0*s0 := by ring
      have e1 : 2^l*s0 ≤ 2^l*15 := Nat.mul_le_mul_left _ (by omega)
      have e2 : 2*s0*s0 ≤ 450 := by nlinarith
      have e3 : 2^l ≤ 2^l*2^l := Nat.le_mul_of_pos_left _ hQ
      rw [e]
      generalize 2^l*2^l = A at *
      generalize 2^l*s0 = B at *
      generalize 2*s0*s0 = C at *
      generalize 2^l = Q at *
      exact ⟨(N + (16*Q+s0) - (512*A+64*B+C))/2, by omega, by omega⟩
    obtain ⟨w, hw, hwl, c, hc⟩ := sq a ha (l+3)
    have hwl' : w ≤ 16*2^l := by rw [show 16*2^l = 2^(l+3+1) by ring]; exact hwl
    have hc' : (a:ℤ) - w^2 = 64*2^l*c := by rw [hc]; ring
    have hw2 : (w:ℤ)^2 ≤ 256*(2^l*2^l) := by
      have : (w:ℤ) ≤ 16*2^l := by exact_mod_cast hwl'
      nlinarith
    have hQ' : (1:ℤ) ≤ 2^l := by exact_mod_cast hQ
    have hl' : (77*(64*(2^l*2^l)):ℤ) ≤ 2*N := by exact_mod_cast hl
    have hu' : (2*N:ℤ) < 308*(64*(2^l*2^l)) := by exact_mod_cast hu
    have hN' : (N:ℤ) + (16*2^l+s0) = 2*(16*2^l+s0)^2 + 2*a := by exact_mod_cast haN
    have hs0' : (s0:ℤ) ≤ 15 := by exact_mod_cast (by omega : s0 ≤ 15)
    have hs00 : (0:ℤ) ≤ s0 := by positivity
    have key : (2*N:ℤ) = 256*2^l*c + (4*(16*2^l+s0)^2 - 2*(16*2^l+s0)) + 4*w^2 := by
      linear_combination 2*hN' + 4*hc'
    refine fin (2*N) (16*2^l+s0+w) (16*2^l+s0-w) (l+8) c ?_ ?_ ?_
    · rw [Nat.cast_sub (by omega)]
      push_cast
      rw [key]; ring
    · have : 0 < 256*2^l*c := by nlinarith
      exact (mul_pos_iff_of_pos_left (by positivity)).1 this
    · have h1 : 256*2^l*c < 256*2^l*(2^(l+8+1)) := by
        have : (2:ℤ)^(l+8+1) = 512*2^l := by ring
        rw [this]; nlinarith [sq_nonneg (w:ℤ)]
      exact lt_of_mul_lt_mul_left h1 (by positivity)
  · obtain ⟨c0, hc0, hs⟩ : ∃ c0 < 4, (2*c0+1)*(2*c0) % 8 = (2*N) % 8 := by
      have : N%4 = 0 ∨ N%4=1 ∨ N%4=2 ∨ N%4=3 := by omega
      rcases this with h | h | h | h
      · exact ⟨0, by norm_num, by omega⟩
      · exact ⟨3, by norm_num, by omega⟩
      · exact ⟨2, by norm_num, by omega⟩
      · exact ⟨1, by norm_num, by omega⟩
    obtain ⟨a, ha, haN⟩ : ∃ a, a % 8 = 1 ∧ 2*N+1 = (2*(16*2^l+c0)+1)*(2*(16*2^l+c0)) + a := by
      have e : (2*(16*2^l+c0)+1)*(2*(16*2^l+c0)) = 1024*(2^l*2^l) + 128*(2^l*c0) + 32*2^l + (2*c0+1)*(2*c0) := by ring
      have e1 : 2^l*c0 ≤ 2^l*3 := Nat.mul_le_mul_left _ (by omega)
      have e2 : (2*c0+1)*(2*c0) ≤ 42 := by nlinarith
      have e3 : 2^l ≤ 2^l*2^l := Nat.le_mul_of_pos_left _ hQ
      rw [e]
      generalize 2^l*2^l = A at *
      generalize 2^l*c0 = B at *
      generalize (2*c0+1)*(2*c0) = C at *
      generalize 2^l = Q at *
      exact ⟨2*N+1 - (1024*A+128*B+32*Q+C), by omega, by omega⟩
    obtain ⟨v, hv, hvl, c, hc⟩ := sq a ha (l+4)
    have hvl' : v ≤ 32*2^l := by rw [show 32*2^l = 2^(l+4+1) by ring]; exact hvl
    have hc' : (a:ℤ) - v^2 = 128*2^l*c := by rw [hc]; ring
    have hw2 : (v:ℤ)^2 ≤ 1024*(2^l*2^l) := by
      have : (v:ℤ) ≤ 32*2^l := by exact_mod_cast hvl'
      nlinarith
    have hQ' : (1:ℤ) ≤ 2^l := by exact_mod_cast hQ
    have hl' : (77*(64*(2^l*2^l)):ℤ) ≤ 2*N+1 := by exact_mod_cast hl
    have hu' : (2*N+1:ℤ) < 308*(64*(2^l*2^l)) := by exact_mod_cast hu
    have hN' : (2*N+1:ℤ) = (2*(16*2^l+c0)+1)*(2*(16*2^l+c0)) + a := by exact_mod_cast haN
    have hs0' : (c0:ℤ) ≤ 3 := by exact_mod_cast (by omega : c0 ≤ 3)
    have hs00 : (0:ℤ) ≤ c0 := by positivity
    have key : (2*N+1:ℤ) = 128*2^l*c + (2*(16*2^l+c0)+1)*(2*(16*2^l+c0)) + v^2 := by
      linear_combination hN' + hc'
    obtain ⟨d, rfl⟩ : ∃ d, v = 2*d+1 := ⟨v/2, by omega⟩
    refine fin (2*N+1) (16*2^l+c0+d+1) (16*2^l+c0-d) (l+7) c ?_ ?_ ?_
    · rw [Nat.cast_sub (by omega)]
      push_cast at key ⊢
      rw [key]; ring
    · have : 0 < 128*2^l*c := by nlinarith
      exact (mul_pos_iff_of_pos_left (by positivity)).1 this
    · have h1 : 128*2^l*c < 128*2^l*(2^(l+7+1)) := by
        have : (2:ℤ)^(l+7+1) = 256*2^l := by ring
        have p1 : (0:ℤ) ≤ (2*(16*2^l+c0)+1)*(2*(16*2^l+c0)) := by positivity
        have p2 : (0:ℤ) ≤ ((2*d+1:ℕ):ℤ)^2 := by positivity
        have p3 : (0:ℤ) < 2^l*2^l := by positivity
        have p4 : 128*2^l*c < 19712*((2:ℤ)^l*2^l) := by linarith
        rw [this]; linarith
      exact lt_of_mul_lt_mul_left h1 (by positivity)

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_oeis_a373688.main := by
  intro n hn
  by_cases h : n ≤ 4928
  · have h1 := List.all_eq_true.1 OMA_H_O.small (n-1) (List.mem_range.2 (by omega))
    rw [show n-1+1 = n by omega] at h1
    unfold OMA_H_O.chk at h1
    obtain ⟨y, _, h2⟩ := List.any_eq_true.1 h1
    obtain ⟨x, _, h3⟩ := List.any_eq_true.1 h2
    have h4 := OMA_H_O.good_prac _ h3
    refine ⟨_, x, y, h4, ?_⟩
    have := h4.1
    unfold OMA.S_oeis_a373688.hexagonal
    omega
  · have h0 : n / 77 ≠ 0 := by omega
    have h1 := Nat.pow_log_le_self 4 h0
    have h2 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) (n/77)
    have h3 : 3 ≤ Nat.log 4 (n/77) := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
    rw [Nat.succ_eq_add_one, pow_succ] at h2
    exact OMA_H_O.big n _ h3 (by omega) (by omega)
