import OMAStatements.S_oeis_a299068_c2

/-! Proof of oeis-a299068-c2. Part (i) is the proof on upstream main (first Lean proof in pull
request 25450 by @ceejcake, shortened in pull request 252218 by @keeperxy), copied with renamed
namespaces. Part (ii): for k = j + 3 in A299159 with p = 6k - 1, q = 4k - 1, r = 12k - 1, the
number n = 12k - 2 = 2p has n^2 (n^2 - 1) = 12 p^2 q r, every divisor is c p^i q^s r^t with c a
divisor of 12, and the case lemmas below go through all 72 x 72 pairs of such forms for d and
d + n, as polynomial equations in j. Part (iii) applies Dickson's conjecture to the forms
4x - 1, 6x - 1, 12x - 1 (admissible, since x = 0 gives -1). -/

namespace OMA.P_a299068_c2
open OMA.S_oeis_a299068_c2

theorem parent : ∀ n : ℕ, 7 < n → 7 ≤ a n := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let T := m * n * (n + 1)
  let N := n * T
  have hN : N = n ^ 2 * (n ^ 2 - 1) := by
    rw [show n ^ 2 - 1 = m * (n + 1) by rw [hm]; exact Nat.sub_eq_of_eq_add (by ring)]
    dsimp [N, T]
    ring
  have pos : N ≠ 0 := by aesop
  have six : 6 ∣ T := by
    simpa [T, hm, Nat.ascFactorial_succ, Nat.factorial_succ, mul_comm, mul_left_comm,
      mul_assoc] using Nat.factorial_dvd_ascFactorial m 3
  have scale {d : ℕ} (h : d ∣ T) : d*n ∣ N := by
    simpa [N, mul_comm] using Nat.mul_dvd_mul_left n h
  have d1 : n ∣ N := dvd_mul_right n T
  have d2 : 2*n ∣ N := scale ((by decide : 2 ∣ 6).trans six)
  have d3 : 3*n ∣ N := scale ((by decide : 3 ∣ 6).trans six)
  have lo : m*n ∣ N := ⟨n*(n+1), by dsimp [N,T]; ring⟩
  have mid : n*n ∣ N := ⟨m*(n+1), by dsimp [N,T]; ring⟩
  have hi : n*(n+1) ∣ N := ⟨m*n, by dsimp [N,T]; ring⟩
  obtain ⟨b, hb⟩ : 2 ∣ m*n := hm ▸ m.two_dvd_mul_add_one
  have hu : n*(n+1) = 2*(b+n) := by grind
  have bg : 3*n < b := by nlinarith
  obtain ⟨x, hx, dx, ex⟩ : ∃ x, (1 < x ∧ x < n ∨ 2*n < x ∧ x < b) ∧ x ∣ N ∧ x+n ∣ N := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · exact ⟨k, Or.inl ⟨by omega, by omega⟩, (show k ∣ n from ⟨2, by omega⟩).trans d1,
        (show k+n ∣ 3*n from ⟨2, by omega⟩).trans d3⟩
    · have four : 4 ∣ T := ⟨k*n*(k+1), by dsimp [T]; rw [show m = 2*k by omega, hk]; ring⟩
      exact ⟨3*n, Or.inr ⟨by omega, bg⟩, d3, by convert scale four using 1 <;> omega⟩
  let L := [1, n, 2*n, b, m*n, n*n, x]
  have nodup : L.Nodup := by
    have : m*n < n*n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    simp [L, List.nodup_cons] <;> omega
  have sub : L.toFinset ⊆ N.divisors.filter (fun d => d+n ∣ N) := by
    intro d hd
    simp [L] at hd
    apply Finset.mem_filter.mpr
    rw [Nat.mem_divisors]
    rcases hd with h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨⟨one_dvd _, pos⟩, by simpa [add_comm] using (dvd_mul_left (n+1) n).trans hi⟩
    · exact ⟨⟨d1, pos⟩, by simpa [two_mul] using d2⟩
    · exact ⟨⟨d2, pos⟩, by convert d3 using 1 <;> omega⟩
    · exact ⟨⟨(show b ∣ m*n from ⟨2, by omega⟩).trans lo, pos⟩,
        (show b+n ∣ n*(n+1) from ⟨2, by omega⟩).trans hi⟩
    · exact ⟨⟨lo, pos⟩, by rwa [← Nat.succ_mul, show m.succ = n by omega]⟩
    · exact ⟨⟨mid, pos⟩, by simpa only [Nat.mul_succ] using hi⟩
    · exact ⟨⟨dx, pos⟩, ex⟩
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nodup, show L.length = 7 by rfl] at count
  simpa only [a, ← hN] using count

theorem forms {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : d ∣ 12 * p ^ 2 * q * r) :
    ∃ c i s t : ℕ, (c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 12) ∧ (i = 0 ∨ i = 1 ∨ i = 2) ∧
      (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ d = c * p ^ i * q ^ s * r ^ t := by
  obtain ⟨y1, t', hy1, ht, rfl⟩ := Nat.dvd_mul.mp h
  obtain ⟨y2, s', hy2, hs, rfl⟩ := Nat.dvd_mul.mp hy1
  obtain ⟨c, i', hc, hi, rfl⟩ := Nat.dvd_mul.mp hy2
  obtain ⟨i, hi2, rfl⟩ := (Nat.dvd_prime_pow hp).1 hi
  have hc' : c ∈ Nat.divisors 12 := Nat.mem_divisors.2 ⟨hc, by norm_num⟩
  rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} from by decide] at hc'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
  refine ⟨c, i, ?_, ?_, hc', by omega, ?_, ?_, ?_⟩
  · exact if s' = 1 then 0 else 1
  · exact if t' = 1 then 0 else 1
  · split_ifs <;> simp
  · split_ifs <;> simp
  · rcases (Nat.dvd_prime hq).1 hs with rfl | rfl <;> rcases (Nat.dvd_prime hr).1 ht with rfl | rfl <;>
      simp [hq.one_lt.ne', hr.one_lt.ne']

theorem pnd (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime) (c s t : ℕ)
    (hc : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 12) :
    ¬ (6*j+17) ∣ c * (6*j+17)^0 * (4*j+11)^s * (12*j+35)^t := by
  intro h
  rw [pow_zero, mul_one] at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)
      omega
  · have := (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow h)
    omega

theorem p0dvd (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime) (c s t : ℕ)
    (hc : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 12) :
    ¬ (6*j+17) ∣ c * (6*j+17)^0 * (4*j+11)^s * (12*j+35)^t + (12*j+34) := by
  intro h
  exact pnd j hp hq hr c s t hc ((Nat.dvd_add_left (Dvd.intro 2 (by ring))).mp h)

theorem rdvd (j X : ℕ) (hX : (12*j+35) ∣ X) : ¬ (12*j+35) ∣ X + (12*j+34) := by
  intro h
  have h' := (Nat.dvd_add_right hX).mp h
  have := Nat.le_of_dvd (by omega) h'
  omega

theorem qdvd (j X : ℕ) (hX : (4*j+11) ∣ X) : ¬ (4*j+11) ∣ X + (12*j+34) := by
  intro h
  have h' := (Nat.dvd_add_right hX).mp h
  rw [show 12*j+34 = (4*j+11)*3 + 1 by ring] at h'
  have h'' := (Nat.dvd_add_right (Dvd.intro 3 rfl)).mp h'
  have := Nat.le_of_dvd one_pos h''
  omega

theorem p2dvd (j X : ℕ) (hX : (6*j+17)^2 ∣ X) : ¬ (6*j+17)^2 ∣ X + (12*j+34) := by
  intro h
  have h' := (Nat.dvd_add_right hX).mp h
  have := Nat.le_of_dvd (by omega) h'
  nlinarith

set_option maxHeartbeats 1000000 in
theorem case0 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : ¬ (6*j+17) ∣ 1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 1 0 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exact Or.inl (by ring)
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case1 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 1 0 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case2 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 1 1 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case3 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : ¬ (6*j+17) ∣ 1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 1 1 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case4 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exact Or.inr (Or.inl (by ring))
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega

set_option maxHeartbeats 1000000 in
theorem case5 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case6 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case7 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case8 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case9 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (1 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case10 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'
          first
          | omega
          | (rcases (show j ≤ 5 ∨ 6 ≤ j by omega) with hj | hj
             · interval_cases j <;> omega
             · have g1 : 6 * j ≤ j^2 := by nlinarith
               have g2 : 6 * j^2 ≤ j^3 := by nlinarith
               have g3 : 6 * j^3 ≤ j^4 := by nlinarith
               omega)
        · exfalso; ring_nf at he'
          first
          | omega
          | (rcases (show j ≤ 5 ∨ 6 ≤ j by omega) with hj | hj
             · interval_cases j <;> omega
             · have g1 : 6 * j ≤ j^2 := by nlinarith
               have g2 : 6 * j^2 ≤ j^3 := by nlinarith
               have g3 : 6 * j^3 ≤ j^4 := by nlinarith
               omega)
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case11 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (1 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (1 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 1 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (1 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case12 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : ¬ (6*j+17) ∣ 2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 2 0 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case13 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 2 0 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case14 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 2 1 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case15 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : ¬ (6*j+17) ∣ 2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 2 1 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case16 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega

set_option maxHeartbeats 1000000 in
theorem case17 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case18 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case19 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case20 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case21 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (2 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case22 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'
          first
          | omega
          | (rcases (show j ≤ 5 ∨ 6 ≤ j by omega) with hj | hj
             · interval_cases j <;> omega
             · have g1 : 6 * j ≤ j^2 := by nlinarith
               have g2 : 6 * j^2 ≤ j^3 := by nlinarith
               have g3 : 6 * j^3 ≤ j^4 := by nlinarith
               omega)
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case23 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (2 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (2 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 2 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (2 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case24 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : ¬ (6*j+17) ∣ 3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 3 0 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case25 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 3 0 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case26 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 3 1 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case27 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : ¬ (6*j+17) ∣ 3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 3 1 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case28 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega

set_option maxHeartbeats 1000000 in
theorem case29 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case30 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case31 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case32 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case33 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (3 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case34 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case35 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (3 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (3 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 3 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (3 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case36 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : ¬ (6*j+17) ∣ 4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 4 0 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case37 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 4 0 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case38 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 4 1 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case39 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : ¬ (6*j+17) ∣ 4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 4 1 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case40 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega

set_option maxHeartbeats 1000000 in
theorem case41 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case42 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case43 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case44 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by ring)))))))
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case45 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (4 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case46 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case47 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (4 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (4 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 4 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (4 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case48 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : ¬ (6*j+17) ∣ 6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 6 0 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case49 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 6 0 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case50 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 6 1 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case51 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : ¬ (6*j+17) ∣ 6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 6 1 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case52 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega

set_option maxHeartbeats 1000000 in
theorem case53 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'
          first
          | omega
          | (rcases (show j ≤ 5 ∨ 6 ≤ j by omega) with hj | hj
             · interval_cases j <;> omega
             · have g1 : 6 * j ≤ j^2 := by nlinarith
               have g2 : 6 * j^2 ≤ j^3 := by nlinarith
               have g3 : 6 * j^3 ≤ j^4 := by nlinarith
               omega)
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case54 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring))))))
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case55 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case56 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case57 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (6 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case58 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case59 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (6 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (6 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 6 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (6 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case60 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : ¬ (6*j+17) ∣ 12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 12 0 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'
          first
          | omega
          | (rcases (show j ≤ 5 ∨ 6 ≤ j by omega) with hj | hj
             · interval_cases j <;> omega
             · have g1 : 6 * j ≤ j^2 := by nlinarith
               have g2 : 6 * j^2 ≤ j^3 := by nlinarith
               have g3 : 6 * j^3 ≤ j^4 := by nlinarith
               omega)
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case61 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 12 0 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case62 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : ¬ (6*j+17) ∣ 12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p0dvd j hp hq hr 12 1 0 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case63 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : ¬ (6*j+17) ∣ 12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p0dvd j hp hq hr 12 1 1 (by norm_num)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
      · exact (Fp (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (by norm_num)) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case64 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'
          first
          | omega
          | (rcases (show j ≤ 5 ∨ 6 ≤ j by omega) with hj | hj
             · interval_cases j <;> omega
             · have g1 : 6 * j ≤ j^2 := by nlinarith
               have g2 : 6 * j^2 ≤ j^3 := by nlinarith
               have g3 : 6 * j^3 ≤ j^4 := by nlinarith
               omega)
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega

set_option maxHeartbeats 1000000 in
theorem case65 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'
          first
          | omega
          | (rcases (show j ≤ 5 ∨ 6 ≤ j by omega) with hj | hj
             · interval_cases j <;> omega
             · have g1 : 6 * j ≤ j^2 := by nlinarith
               have g2 : 6 * j^2 ≤ j^3 := by nlinarith
               have g3 : 6 * j^3 ≤ j^4 := by nlinarith
               omega)
        · exfalso; ring_nf at he'
          first
          | omega
          | (rcases (show j ≤ 5 ∨ 6 ≤ j by omega) with hj | hj
             · interval_cases j <;> omega
             · have g1 : 6 * j ≤ j^2 := by nlinarith
               have g2 : 6 * j^2 ≤ j^3 := by nlinarith
               have g3 : 6 * j^3 ≤ j^4 := by nlinarith
               omega)
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case66 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case67 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case68 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fp : (6*j+17) ∣ 12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case69 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (12 * (6*j+17)^1 * (4*j+11)^0 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

set_option maxHeartbeats 1000000 in
theorem case70 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fq : ¬ (4*j+11) ∣ 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := qdvd j _ (Dvd.intro_left (12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^0) (by ring))
  have Fp : (6*j+17) ∣ 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := Dvd.intro_left (12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^0 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0 + (12*j+34) := p2dvd j _ (Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim

set_option maxHeartbeats 1000000 in
theorem case71 (j : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (he : 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    ∀ d, d = 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 → d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨ d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  rintro d rfl
  have h1 : j ≤ j^2 := by nlinarith
  have h2 : j^2 ≤ j^3 := by nlinarith
  have h3 : j^3 ≤ j^4 := by nlinarith
  have Fr : ¬ (12*j+35) ∣ 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := rdvd j _ (Dvd.intro_left (12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^0) (by ring))
  have Fq : ¬ (4*j+11) ∣ 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := qdvd j _ (Dvd.intro_left (12 * (6*j+17)^2 * (4*j+11)^0 * (12*j+35)^1) (by ring))
  have Fp : (6*j+17) ∣ 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := Dvd.intro_left (12 * (6*j+17)^1 * (4*j+11)^1 * (12*j+35)^1 + 2) (by ring)
  have Fp2 : ¬ (6*j+17)^2 ∣ 12 * (6*j+17)^2 * (4*j+11)^1 * (12*j+35)^1 + (12*j+34) := p2dvd j _ (Dvd.intro_left (12 * (6*j+17)^0 * (4*j+11)^1 * (12*j+35)^1) (by ring))
  obtain ⟨c', i', s', t', hc', hi', hs', ht', he'⟩ := forms hp hq hr he
  rcases ht' with rfl|rfl
  · rcases hs' with rfl|rfl
    · rcases hi' with rfl|rfl|rfl
      · exact (pnd j hp hq hr c' _ _ hc' (by rw [← he']; exact Fp)).elim
      · rcases hc' with rfl|rfl|rfl|rfl|rfl|rfl
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
        · exfalso; ring_nf at he'; omega
      · exact (Fp2 (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _) _)).elim
    · exact (Fq (by rw [he']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _) _)).elim
  · exact (Fr (by rw [he']; exact Dvd.dvd.mul_left (dvd_pow_self _ one_ne_zero) _)).elim

theorem classify (j d : ℕ) (hp : (6*j+17).Prime) (hq : (4*j+11).Prime) (hr : (12*j+35).Prime)
    (hd : d ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35))
    (he : d + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35)) :
    d = 1 ∨ d = 6*j+17 ∨ d = 2*(6*j+17) ∨ d = 4*(6*j+17) ∨ d = 3*(6*j+17)*(4*j+11) ∨
      d = 6*(6*j+17)*(4*j+11) ∨ d = 4*(6*j+17)^2 := by
  obtain ⟨c, i, s, t, hc, hi, hs, ht, hdf⟩ := forms hp hq hr hd
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hi with rfl|rfl|rfl <;> rcases hs with rfl|rfl <;>
    rcases ht with rfl|rfl
  exacts [case0 j hp hq hr (by rw [← hdf]; exact he) d hdf, case1 j hp hq hr (by rw [← hdf]; exact he) d hdf, case2 j hp hq hr (by rw [← hdf]; exact he) d hdf, case3 j hp hq hr (by rw [← hdf]; exact he) d hdf, case4 j hp hq hr (by rw [← hdf]; exact he) d hdf, case5 j hp hq hr (by rw [← hdf]; exact he) d hdf, case6 j hp hq hr (by rw [← hdf]; exact he) d hdf, case7 j hp hq hr (by rw [← hdf]; exact he) d hdf, case8 j hp hq hr (by rw [← hdf]; exact he) d hdf, case9 j hp hq hr (by rw [← hdf]; exact he) d hdf, case10 j hp hq hr (by rw [← hdf]; exact he) d hdf, case11 j hp hq hr (by rw [← hdf]; exact he) d hdf, case12 j hp hq hr (by rw [← hdf]; exact he) d hdf, case13 j hp hq hr (by rw [← hdf]; exact he) d hdf, case14 j hp hq hr (by rw [← hdf]; exact he) d hdf, case15 j hp hq hr (by rw [← hdf]; exact he) d hdf, case16 j hp hq hr (by rw [← hdf]; exact he) d hdf, case17 j hp hq hr (by rw [← hdf]; exact he) d hdf, case18 j hp hq hr (by rw [← hdf]; exact he) d hdf, case19 j hp hq hr (by rw [← hdf]; exact he) d hdf, case20 j hp hq hr (by rw [← hdf]; exact he) d hdf, case21 j hp hq hr (by rw [← hdf]; exact he) d hdf, case22 j hp hq hr (by rw [← hdf]; exact he) d hdf, case23 j hp hq hr (by rw [← hdf]; exact he) d hdf, case24 j hp hq hr (by rw [← hdf]; exact he) d hdf, case25 j hp hq hr (by rw [← hdf]; exact he) d hdf, case26 j hp hq hr (by rw [← hdf]; exact he) d hdf, case27 j hp hq hr (by rw [← hdf]; exact he) d hdf, case28 j hp hq hr (by rw [← hdf]; exact he) d hdf, case29 j hp hq hr (by rw [← hdf]; exact he) d hdf, case30 j hp hq hr (by rw [← hdf]; exact he) d hdf, case31 j hp hq hr (by rw [← hdf]; exact he) d hdf, case32 j hp hq hr (by rw [← hdf]; exact he) d hdf, case33 j hp hq hr (by rw [← hdf]; exact he) d hdf, case34 j hp hq hr (by rw [← hdf]; exact he) d hdf, case35 j hp hq hr (by rw [← hdf]; exact he) d hdf, case36 j hp hq hr (by rw [← hdf]; exact he) d hdf, case37 j hp hq hr (by rw [← hdf]; exact he) d hdf, case38 j hp hq hr (by rw [← hdf]; exact he) d hdf, case39 j hp hq hr (by rw [← hdf]; exact he) d hdf, case40 j hp hq hr (by rw [← hdf]; exact he) d hdf, case41 j hp hq hr (by rw [← hdf]; exact he) d hdf, case42 j hp hq hr (by rw [← hdf]; exact he) d hdf, case43 j hp hq hr (by rw [← hdf]; exact he) d hdf, case44 j hp hq hr (by rw [← hdf]; exact he) d hdf, case45 j hp hq hr (by rw [← hdf]; exact he) d hdf, case46 j hp hq hr (by rw [← hdf]; exact he) d hdf, case47 j hp hq hr (by rw [← hdf]; exact he) d hdf, case48 j hp hq hr (by rw [← hdf]; exact he) d hdf, case49 j hp hq hr (by rw [← hdf]; exact he) d hdf, case50 j hp hq hr (by rw [← hdf]; exact he) d hdf, case51 j hp hq hr (by rw [← hdf]; exact he) d hdf, case52 j hp hq hr (by rw [← hdf]; exact he) d hdf, case53 j hp hq hr (by rw [← hdf]; exact he) d hdf, case54 j hp hq hr (by rw [← hdf]; exact he) d hdf, case55 j hp hq hr (by rw [← hdf]; exact he) d hdf, case56 j hp hq hr (by rw [← hdf]; exact he) d hdf, case57 j hp hq hr (by rw [← hdf]; exact he) d hdf, case58 j hp hq hr (by rw [← hdf]; exact he) d hdf, case59 j hp hq hr (by rw [← hdf]; exact he) d hdf, case60 j hp hq hr (by rw [← hdf]; exact he) d hdf, case61 j hp hq hr (by rw [← hdf]; exact he) d hdf, case62 j hp hq hr (by rw [← hdf]; exact he) d hdf, case63 j hp hq hr (by rw [← hdf]; exact he) d hdf, case64 j hp hq hr (by rw [← hdf]; exact he) d hdf, case65 j hp hq hr (by rw [← hdf]; exact he) d hdf, case66 j hp hq hr (by rw [← hdf]; exact he) d hdf, case67 j hp hq hr (by rw [← hdf]; exact he) d hdf, case68 j hp hq hr (by rw [← hdf]; exact he) d hdf, case69 j hp hq hr (by rw [← hdf]; exact he) d hdf, case70 j hp hq hr (by rw [← hdf]; exact he) d hdf, case71 j hp hq hr (by rw [← hdf]; exact he) d hdf]

theorem value (k : ℕ) (hk : 3 ≤ k) (h : InA299159 k) : a (12 * k - 2) = 7 := by
  obtain ⟨hq, hp, hr⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rw [show 4 * (j + 3) - 1 = 4 * j + 11 by omega] at hq
  rw [show 6 * (j + 3) - 1 = 6 * j + 17 by omega] at hp
  rw [show 12 * (j + 3) - 1 = 12 * j + 35 by omega] at hr
  rw [show 12 * (j + 3) - 2 = 12 * j + 34 by omega]
  have hN : (12*j+34)^2 * ((12*j+34)^2 - 1) = 12 * (6*j+17)^2 * (4*j+11) * (12*j+35) := by
    rw [show (12*j+34)^2 = 3*(4*j+11)*(12*j+35) + 1 by ring, Nat.add_sub_cancel]
    ring
  have hN0 : 12 * (6*j+17)^2 * (4*j+11) * (12*j+35) ≠ 0 := by positivity
  have hS : ((12 * (6*j+17)^2 * (4*j+11) * (12*j+35)).divisors.filter
      (fun d => d + (12*j+34) ∣ 12 * (6*j+17)^2 * (4*j+11) * (12*j+35))) =
      ({1, 6*j+17, 2*(6*j+17), 4*(6*j+17), 3*(6*j+17)*(4*j+11), 6*(6*j+17)*(4*j+11),
        4*(6*j+17)^2} : Finset ℕ) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, -⟩, he⟩
      exact classify j d hp hq hr hd he
    · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact ⟨⟨one_dvd _, hN0⟩, ⟨12 * (6*j+17)^2 * (4*j+11), by ring⟩⟩
      · exact ⟨⟨⟨12 * (6*j+17) * (4*j+11) * (12*j+35), by ring⟩, hN0⟩,
          ⟨4 * (6*j+17) * (4*j+11) * (12*j+35), by ring⟩⟩
      · exact ⟨⟨⟨6 * (6*j+17) * (4*j+11) * (12*j+35), by ring⟩, hN0⟩,
          ⟨3 * (6*j+17) * (4*j+11) * (12*j+35), by ring⟩⟩
      · exact ⟨⟨⟨3 * (6*j+17) * (4*j+11) * (12*j+35), by ring⟩, hN0⟩,
          ⟨2 * (6*j+17) * (4*j+11) * (12*j+35), by ring⟩⟩
      · exact ⟨⟨⟨4 * (6*j+17) * (12*j+35), by ring⟩, hN0⟩, ⟨12 * (6*j+17) * (4*j+11), by ring⟩⟩
      · exact ⟨⟨⟨2 * (6*j+17) * (12*j+35), by ring⟩, hN0⟩, ⟨3 * (4*j+11) * (12*j+35), by ring⟩⟩
      · exact ⟨⟨⟨3 * (4*j+11) * (12*j+35), by ring⟩, hN0⟩, ⟨6 * (6*j+17) * (4*j+11), by ring⟩⟩
  unfold a
  rw [hN, hS]
  have h1 : j ≤ j^2 := by nlinarith
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  all_goals ring_nf
  all_goals omega

theorem dickson (hD : DicksonConjecture) :
    Set.Infinite {k : ℕ | InA299159 k} ∧ Set.Infinite {n : ℕ | a n = 7} := by
  have adm : ∀ p : ℕ, p.Prime → ∃ x : ℤ, ∀ i, ¬ (p : ℤ) ∣ (![4, 6, 12] : Fin 3 → ℤ) i * x +
      (![-1, -1, -1] : Fin 3 → ℤ) i := by
    intro p hp
    refine ⟨0, fun i => ?_⟩
    simp only [mul_zero, zero_add]
    have : (![-1, -1, -1] : Fin 3 → ℤ) i = -1 := by fin_cases i <;> rfl
    rw [this, dvd_neg, Int.natCast_dvd_ofNat, Nat.dvd_one]
    exact hp.one_lt.ne'
  have hinf := hD 3 ![4, 6, 12] ![-1, -1, -1] (fun i => by fin_cases i <;> decide) adm
  have sub : {x : ℕ | ∀ i, Prime ((![4, 6, 12] : Fin 3 → ℤ) i * (x : ℤ) +
      (![-1, -1, -1] : Fin 3 → ℤ) i)} ⊆ {k : ℕ | InA299159 k} := by
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hx1 : 1 ≤ x := by
      rcases Nat.eq_zero_or_pos x with rfl | h
      · exact absurd h0 (by simp [Prime])
      · exact h
    have c0 : (4 * (x : ℤ) + -1) = ((4 * x - 1 : ℕ) : ℤ) := by push_cast [show 1 ≤ 4 * x by omega]; ring
    have c1 : (6 * (x : ℤ) + -1) = ((6 * x - 1 : ℕ) : ℤ) := by push_cast [show 1 ≤ 6 * x by omega]; ring
    have c2 : (12 * (x : ℤ) + -1) = ((12 * x - 1 : ℕ) : ℤ) := by push_cast [show 1 ≤ 12 * x by omega]; ring
    rw [c0, ← Nat.prime_iff_prime_int] at h0
    rw [c1, ← Nat.prime_iff_prime_int] at h1
    rw [c2, ← Nat.prime_iff_prime_int] at h2
    exact ⟨h0, h1, h2⟩
  have hA : Set.Infinite {k : ℕ | InA299159 k} := hinf.mono sub
  refine ⟨hA, ?_⟩
  have hT : Set.Infinite ({k : ℕ | InA299159 k} \ Set.Iio 3) := hA.sdiff (Set.finite_Iio 3)
  have himg := hT.image (f := fun k => 12 * k - 2) (fun x hx y hy hxy => by
    simp only [Set.mem_sdiff, Set.mem_Iio, not_lt] at hx hy
    simp only at hxy
    omega)
  refine himg.mono ?_
  rintro n ⟨k, ⟨hk, hk3⟩, rfl⟩
  simp only [Set.mem_Iio, not_lt] at hk3
  exact value k hk3 hk


end OMA.P_a299068_c2

open OMA.S_oeis_a299068_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299068_c2.main :=
  ⟨OMA.P_a299068_c2.parent, OMA.P_a299068_c2.value, OMA.P_a299068_c2.dickson⟩
