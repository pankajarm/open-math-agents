import OMAStatements.S_oeis_a179651
import Mathlib

namespace OMA.W227

open OMA.S_oeis_a179651

def Q (n R : ℕ) : Prop := ∀ x : ℕ, x ≤ R → ∃ s ⊆ n.divisors, ∑ i ∈ s, i = x

theorem Q_mono {n R R' : ℕ} (h : Q n R) (hR : R' ≤ R) : Q n R' :=
  fun x hx => h x (hx.trans hR)

theorem Q_mul {n R u : ℕ} (hn : n ≠ 0) (h : Q n R) (hu : 1 < u) (hc : Nat.Coprime n u)
    (huR : u ≤ R + 1) : Q (n * u) (R * (u + 1)) := by
  intro x hx
  have hu0 : 0 < u := by omega
  set q := min (x / u) R with hq
  have hqR : q ≤ R := min_le_right _ _
  have hqx : u * q ≤ x := by
    have : q ≤ x / u := min_le_left _ _
    calc u * q ≤ u * (x / u) := Nat.mul_le_mul_left u this
      _ ≤ x := Nat.mul_div_le x u
  have hr : x - u * q ≤ R := by
    rcases le_total (x / u) R with h1 | h1
    · have : q = x / u := min_eq_left h1
      rw [this]
      have := Nat.mod_lt x hu0
      have := Nat.div_add_mod x u
      have : x - u * (x / u) = x % u := by omega
      omega
    · have : q = R := min_eq_right h1
      rw [this]
      have : R * (u + 1) = u * R + R := by ring
      omega
  obtain ⟨s1, hs1, hs1sum⟩ := h q hqR
  obtain ⟨s2, hs2, hs2sum⟩ := h (x - u * q) hr
  refine ⟨s1.image (fun d => d * u) ∪ s2, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      have hd' := hs1 hd
      rw [Nat.mem_divisors] at hd' ⊢
      exact ⟨Nat.mul_dvd_mul_right hd'.1 u, Nat.mul_ne_zero hn (by omega)⟩
    · have hd' := hs2 ht
      rw [Nat.mem_divisors] at hd' ⊢
      exact ⟨Dvd.dvd.mul_right hd'.1 u, Nat.mul_ne_zero hn (by omega)⟩
  · have hdisj : Disjoint (s1.image (fun d => d * u)) s2 := by
      rw [Finset.disjoint_left]
      intro t ht ht2
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      have h2 := (Nat.mem_divisors.mp (hs2 ht2)).1
      have h3 : u ∣ n := (Dvd.intro_left d rfl).trans h2
      have : u = 1 := Nat.Coprime.eq_one_of_dvd hc.symm h3
      omega
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hu0 hab),
      ← Finset.sum_mul, hs1sum, hs2sum]
    rw [mul_comm q u]
    omega

theorem Q_two : Q 2 3 := by
  intro x hx
  interval_cases x
  · exact ⟨∅, by simp, by simp⟩
  · exact ⟨{1}, by decide, by simp⟩
  · exact ⟨{2}, by decide, by simp⟩
  · exact ⟨{1, 2}, by decide, by simp⟩

theorem sq_aux (N : ℕ) (h : 1 ≤ N) : 2 * (N - 1) * (N + 1) = 2 * (N * N - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, N = t + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : (t + 1) * (t + 1) - 1 = t * (t + 2) := by
    have : (t + 1) * (t + 1) = t * (t + 2) + 1 := by ring
    omega
  rw [this]; ring

theorem fermat_chain (k : ℕ) : Q (2 * (2 ^ (2 ^ k) - 1)) (2 * (2 ^ (2 ^ k) - 1)) := by
  induction k with
  | zero => exact Q_mono Q_two (by norm_num)
  | succ k ih =>
    set N := 2 ^ (2 ^ k) with hN
    have hN2 : 2 ≤ N := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) this
    have hNe : Even N := by
      rw [hN]
      exact (Nat.even_pow.mpr ⟨even_two, by positivity⟩)
    have hsq : 2 ^ (2 ^ (k + 1)) = N * N := by
      rw [hN, pow_succ, pow_mul, sq]
    rw [hsq]
    have hc : Nat.Coprime (2 * (N - 1)) (N + 1) := by
      apply Nat.Coprime.symm
      apply Nat.Coprime.mul_right
      · obtain ⟨t, ht⟩ := hNe
        rw [Nat.coprime_two_right]
        exact ⟨t, by omega⟩
      · have e : N + 1 = 2 + (N - 1) := by omega
        rw [e, Nat.coprime_add_self_left]
        obtain ⟨t, ht⟩ := hNe
        rw [Nat.coprime_two_left]
        exact ⟨t - 1, by omega⟩
    have h := Q_mul (by omega) ih (by omega) hc (by omega)
    have e1 : 2 * (N - 1) * (N + 1) = 2 * (N * N - 1) := sq_aux N (by omega)
    rw [e1] at h
    refine Q_mono h ?_
    rw [← e1]
    exact Nat.mul_le_mul_left _ (by omega)

theorem practical_of_Q {n : ℕ} (hn : 0 < n) (h : Q n n) : IsPractical n := ⟨hn, h⟩

theorem odd_not_practical {x : ℕ} (hx : Odd x) (h2 : 2 ≤ x) : ¬ IsPractical x := by
  rintro ⟨_, h⟩
  obtain ⟨s, hs, hsum⟩ := h 2 h2
  have hall : ∀ d ∈ s, d = 1 := by
    intro d hd
    have hle : d ≤ 2 := hsum ▸ Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
    have hdv := (Nat.mem_divisors.mp (hs hd)).1
    have hodd : Odd d := Odd.of_dvd_nat hx hdv
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdv (by omega)
    obtain ⟨t, ht⟩ := hodd
    omega
  have : s ⊆ {1} := fun d hd => by simp [hall d hd]
  have := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) this
  simp at this
  omega

theorem even_of_practical {x : ℕ} (h : IsPractical x) (h2 : 2 ≤ x) : Even x := by
  by_contra hne
  exact odd_not_practical (Nat.not_even_iff_odd.mp hne) h2 h

theorem not_practical_shift (L i : ℕ) (hi1 : 1 ≤ i) (hiL : i ≤ L) :
    ¬ IsPractical ((L * L + 1).factorial + i) := by
  rintro ⟨_, h⟩
  set T := L * L + 1
  obtain ⟨s, hs, hsum⟩ := h T (by have := Nat.self_le_factorial T; omega)
  have hsub : s ⊆ i.divisors := by
    intro d hd
    have hle : d ≤ T := hsum ▸ Finset.single_le_sum (fun i _ => Nat.zero_le i) hd
    have hdv := (Nat.mem_divisors.mp (hs hd)).1
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdv (by positivity)
    have h1 : d ∣ T.factorial := Nat.dvd_factorial hpos hle
    have h2 : d ∣ i := (Nat.dvd_add_right h1).mp hdv
    exact Nat.mem_divisors.mpr ⟨h2, by omega⟩
  have hb : ∑ d ∈ s, d ≤ s.card * i := by
    have := Finset.sum_le_card_nsmul s (fun d => d) i (fun d hd => Nat.divisor_le (hsub hd))
    simpa using this
  have hc : s.card ≤ i := (Finset.card_le_card hsub).trans (Nat.card_divisors_le_self i)
  have : s.card * i ≤ L * L := Nat.mul_le_mul (hc.trans hiL) hiL
  omega

end OMA.W227

open Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a179651.main := by
  classical
  have hinf := OMA.S_oeis_a179651.infinite_practicals
  set P := OMA.S_oeis_a179651.IsPractical with hP
  have hmem : ∀ k, P (OMA.S_oeis_a179651.practical k) := fun k => Nat.nth_mem_of_infinite hinf k
  have hmono : StrictMono OMA.S_oeis_a179651.practical := Nat.nth_strictMono hinf
  have hpos : ∀ k, 0 < OMA.S_oeis_a179651.practical k := fun k => (hmem k).1
  have hA : ∀ n, OMA.S_oeis_a179651.a n =
      OMA.S_oeis_a179651.practical (n + 1) - OMA.S_oeis_a179651.practical n := fun n => rfl
  -- consecutive: if P m then practical (count m) = m
  have hcount : ∀ m, P m → OMA.S_oeis_a179651.practical (Nat.count P m) = m :=
    fun m hm => Nat.nth_count hm
  -- (i) eventually ≥ 2
  have hge : ∀ n, 1 ≤ n → 2 ≤ OMA.S_oeis_a179651.a n := by
    intro n hn
    have h1 : 2 ≤ OMA.S_oeis_a179651.practical n := by
      have := hmono (show 0 < n by omega)
      have := hpos 0
      omega
    have h2 := hmono (Nat.lt_add_one n)
    obtain ⟨x, hx⟩ := OMA.W227.even_of_practical (hmem n) h1
    obtain ⟨y, hy⟩ := OMA.W227.even_of_practical (hmem (n + 1)) (by omega)
    rw [hA]
    omega
  -- twins
  have htwin : ∀ N, ∃ n, N ≤ n ∧ OMA.S_oeis_a179651.a n = 2 := by
    intro N
    set k := OMA.S_oeis_a179651.practical N
    set M := 2 ^ (2 ^ k) with hM
    have hMk : k < M := by
      calc k < 2 ^ k := Nat.lt_two_pow_self
        _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le
    have hM2 : 2 ≤ M := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) this
    set m := 2 * (M - 1) with hm
    have hPm : P m := OMA.W227.practical_of_Q (by omega) (OMA.W227.fermat_chain k)
    have hPm2 : P (m + 2) := by
      have : m + 2 = 2 ^ (2 ^ k + 1) := by rw [pow_succ, ← hM]; omega
      rw [this]; exact OMA.S_oeis_a179651.two_pow_isPractical _
    have hPm1 : ¬ P (m + 1) := OMA.W227.odd_not_practical ⟨M - 1, by omega⟩ (by omega)
    refine ⟨Nat.count P m, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have := hmono hlt
      rw [hcount m hPm] at this
      omega
    · have hc2 : Nat.count P (m + 2) = Nat.count P m + 1 := by
        rw [Nat.count_succ, Nat.count_succ, if_pos hPm, if_neg hPm1]
      have := hcount (m + 2) hPm2
      rw [hc2] at this
      rw [hA, this, hcount m hPm]
      omega
  refine ⟨?_, ?_⟩
  · rw [Filter.liminf_eq]
    apply IsGreatest.csSup_eq
    constructor
    · show ∀ᶠ n in atTop, (2 : ℝ) ≤ (OMA.S_oeis_a179651.a n : ℝ)
      rw [Filter.eventually_atTop]
      exact ⟨1, fun n hn => by exact_mod_cast hge n hn⟩
    · intro b hb
      change ∀ᶠ n in atTop, b ≤ (OMA.S_oeis_a179651.a n : ℝ) at hb
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
      obtain ⟨n, hn, h2⟩ := htwin N
      have := hN n hn
      rw [h2] at this
      exact_mod_cast this
  · rintro ⟨B, hB⟩
    set L := B + 1
    set N := (L * L + 1).factorial with hNdef
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hP1 : P 1 := by
      have := OMA.S_oeis_a179651.two_pow_isPractical 0
      simpa using this
    set n0 := Nat.findGreatest P N with hn0
    have hPn0 : P n0 := Nat.findGreatest_spec hN1 hP1
    have hn0N : n0 ≤ N := Nat.findGreatest_le N
    set c := Nat.count P n0
    have hc : OMA.S_oeis_a179651.practical c = n0 := hcount n0 hPn0
    set y := OMA.S_oeis_a179651.practical (c + 1)
    have hy : n0 < y := by have := hmono (Nat.lt_add_one c); rw [hc] at this; exact this
    have hyN : N < y := by
      by_contra hle
      push Not at hle
      have := Nat.le_findGreatest hle (hmem (c + 1))
      omega
    have hyL : N + L < y := by
      by_contra hle
      push Not at hle
      have := OMA.W227.not_practical_shift L (y - N) (by omega) (by omega)
      rw [← hNdef, show N + (y - N) = y by omega] at this
      exact this (hmem (c + 1))
    have := hB ⟨c, rfl⟩
    rw [hA, hc] at this
    omega
