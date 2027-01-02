import OMAStatements.S_oeis_a176948_c2
import Mathlib

/-!
First conjunct: the merged proof proofs/oeis-a176948.lean (filer @xor2k by fork byte-match; PR not
found), copied: namespace renamed to the -c2 statement's, final `OMA.solution` renamed
`parent_main`.

New: hexagonal m(2m-1) is triangular with index 2m-1. a(n) = 0 iff n = 6: for n /= 6 the parent's
witness N (or N = 3 for n = 3) has N >= 3 and A176774(N) = n; for n = 6 every x with
A176774(x) = 6 is hexagonal, hence triangular, a contradiction. a(p) = p: p is p-gonal (m = 2);
2p = m((k-2)(m-1) + 2) forces k = p or a contradiction for 3 <= k < p (p divides m or the cofactor);
every 3 <= x < p has A176774(x) <= x < p.
-/

namespace OMA.S_oeis_a176948_c2

private def quad (A B C x : ℤ) : ℤ := A * x ^ 2 + B * x + C

/-- Refine an arithmetic progression so the quadratic has a prime divisor
of multiplicity one throughout it. -/
private theorem refine (A B C x M : ℤ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 ≤ x) (hM : 0 < M) (hD : B ^ 2 - 4 * A * C ≠ 0) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 < v ∧
      ∀ t : ℤ, ∀ z : ℤ, quad A B C (x + M * (u + v * t)) ≠ z ^ 2 := by
  let D := B ^ 2 - 4 * A * C
  let c := quad A B C x
  let T := M * D ^ 2
  have hc : 0 < c := by
    dsimp [c, quad]
    positivity
  have hT : 0 < T := mul_pos hM (sq_pos_of_ne_zero hD)
  let r := x + c * T
  let E := 2 * A * x + B + A * c * T
  have hE : 0 < E := by
    dsimp [E]
    positivity
  -- The quotient at r is 1 modulo T, so its prime divisors avoid M and D.
  let Q := 1 + T * E
  have hQ : 1 < Q := by
    dsimp [Q]
    linarith [mul_pos hT hE]
  have hQr : quad A B C r = c * Q := by
    dsimp [quad, r, Q, E, c]
    ring
  have hQpos : 0 ≤ Q := by omega
  have hQabs : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg hQpos
  have hQne : Q.natAbs ≠ 1 := by omega
  obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd hQne
  let P : ℤ := p
  have hP : Prime P := Nat.prime_iff_prime_int.mp hp
  have hPpos : 0 < P := by dsimp [P]; exact_mod_cast hp.pos
  have hpQ' : P ∣ Q := Int.natCast_dvd.mpr hpQ
  have hpT : ¬ P ∣ T := by
    intro hh
    apply hP.not_dvd_one
    have hd := dvd_sub hpQ' (dvd_mul_of_dvd_left hh E)
    simpa [Q] using hd
  have hpM : ¬ P ∣ M := fun hh => hpT (dvd_mul_of_dvd_left hh _)
  have hpD : ¬ P ∣ D := by
    intro hh
    apply hpT
    simpa only [T, pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hh D) M
  have hpr : P ∣ quad A B C r := hQr ▸ dvd_mul_of_dvd_right hpQ' c
  have hpder : ¬ P ∣ 2 * A * r + B := by
    intro hh
    apply hpD
    have hsq : P ∣ (2 * A * r + B) ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hh _
    have hd := dvd_sub hsq (dvd_mul_of_dvd_right hpr (4 * A))
    convert hd using 1 <;> (first | rfl | dsimp [D, quad]; ring)
  let w := c * D ^ 2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hr : x + M * w = r := by dsimp [w, r, T]; ring
  have finish (u : ℤ) (hu : 0 ≤ u)
      (hdiv : P ∣ quad A B C (x + M * u))
      (hndiv : ¬ P ^ 2 ∣ quad A B C (x + M * u)) :
      ∃ u v : ℤ, 0 ≤ u ∧ 0 < v ∧
        ∀ t : ℤ, ∀ z : ℤ, quad A B C (x + M * (u + v * t)) ≠ z ^ 2 := by
    refine ⟨u, P ^ 2, hu, sq_pos_of_pos hPpos, ?_⟩
    intro t z hz
    let y := x + M * u
    have hdiff : P ^ 2 ∣ quad A B C (x + M * (u + P ^ 2 * t)) - quad A B C y := by
      refine ⟨M * t * (2 * A * y + B + A * M * P ^ 2 * t), ?_⟩
      dsimp [quad, y]
      ring
    rw [hz] at hdiff
    have hzdiv : P ∣ z ^ 2 := by
      have hh := dvd_add ((show P ∣ P ^ 2 by rw [pow_two]; exact dvd_mul_right P P).trans hdiff) hdiv
      convert hh using 1 <;> (first | rfl | ring)
    have hzz : P ∣ z :=
      (hP.dvd_mul.mp (by simpa only [pow_two] using hzdiv)).elim id id
    obtain ⟨j, hj⟩ := hzz
    have hs : P ^ 2 ∣ z ^ 2 := ⟨j ^ 2, by rw [hj]; ring⟩
    apply hndiv
    convert dvd_sub hs hdiff using 1 <;> (first | rfl | ring)
  -- If r is a root modulo P², shifting by M * P makes the value divisible by P exactly once.
  by_cases h : P ^ 2 ∣ quad A B C r
  · have hstep : quad A B C (r + M * P) - quad A B C r =
        P * (M * (2 * A * r + B + A * M * P)) := by
      dsimp [quad]
      ring
    have hdiff : P ∣ quad A B C (r + M * P) - quad A B C r := by
      rw [hstep]
      exact dvd_mul_right _ _
    have hnext : P ∣ quad A B C (r + M * P) := by
      convert dvd_add hdiff hpr using 1 <;> (first | rfl | ring)
    have hnnext : ¬ P ^ 2 ∣ quad A B C (r + M * P) := by
      intro hh
      have hd := dvd_sub hh h
      rw [hstep, pow_two, mul_dvd_mul_iff_left (ne_of_gt hPpos)] at hd
      have he := (hP.dvd_mul.mp hd).resolve_left hpM
      apply hpder
      convert dvd_sub he (dvd_mul_left P (A * M)) using 1 <;> (first | rfl | ring)
    have heq : x + M * (w + P) = r + M * P := by rw [mul_add, ← add_assoc, hr]
    exact finish (w + P) (by positivity) (heq.symm ▸ hnext) (heq.symm ▸ hnnext)
  · exact finish w hw (hr.symm ▸ hpr) (hr.symm ▸ h)


/-- Twice the n-gonal number of index x + 1. -/
private def twice (n : ℕ) (x : ℤ) : ℤ :=
  ((n : ℤ) - 2) * x ^ 2 + (n : ℤ) * x + 2

private theorem avoidEarlier (n : ℕ) (hn : 4 ≤ n) (h6 : n ≠ 6)
    (j : ℕ) (hj : j ≤ n) :
    ∃ x M : ℤ, 0 ≤ x ∧ 0 < M ∧
      ∀ t : ℤ, ∀ k : ℕ, 3 ≤ k → k < j → ∀ z : ℤ,
        4 * ((k : ℤ) - 2) * twice n (x + M * t) + ((k : ℤ) - 4) ^ 2 ≠ z ^ 2 := by
  induction j with
  | zero =>
    exact ⟨0, 1, by norm_num, by norm_num, by omega⟩
  | succ j ih =>
    obtain ⟨x, M, hx, hM, hold⟩ := ih (by omega)
    by_cases h3 : 3 ≤ j
    · let a : ℤ := (n : ℤ) - 2
      let b : ℤ := (j : ℤ) - 2
      have ha : 2 ≤ a := by dsimp [a]; omega
      have hb : 1 ≤ b := by dsimp [b]; omega
      have hab : b < a := by dsimp [a, b]; omega
      have hab4 : a * b ≠ 4 := by
        by_cases h : b = 1
        · rw [h, mul_one]
          dsimp [a]
          omega
        · have hb2 : 2 ≤ b := by omega
          have ha3 : 3 ≤ a := by omega
          nlinarith [mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ b - 2 by omega)]
      let A := 4 * b * a
      let B := 4 * b * (a + 2)
      let C := (b + 2) ^ 2
      have hdisc : B ^ 2 - 4 * A * C ≠ 0 := by
        have he : B ^ 2 - 4 * A * C = 16 * b * (a - b) * (a * b - 4) := by
          dsimp [A, B, C]
          ring
        rw [he]
        exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hab4)
      obtain ⟨u, v, hu, hv, hnew⟩ :=
        refine A B C x M (by dsimp [A]; positivity) (by dsimp [B]; positivity)
          (by dsimp [C]; positivity) hx hM hdisc
      refine ⟨x + M * u, M * v, by positivity, by positivity, ?_⟩
      intro t k hk hkj z
      have he : x + M * u + M * v * t = x + M * (u + v * t) := by ring
      rw [he]
      by_cases h : k = j
      · subst k
        have he' (y : ℤ) :
            4 * ((j : ℤ) - 2) * twice n y + ((j : ℤ) - 4) ^ 2 = quad A B C y := by
          dsimp [twice, quad, A, B, C, a, b]
          ring
        rw [he']
        exact hnew t z
      · exact hold _ k hk (by omega) z
    · exact ⟨x, M, hx, hM, fun t k hk hkj => hold t k hk (by omega)⟩

end OMA.S_oeis_a176948_c2

open OMA.S_oeis_a176948_c2 in
private theorem parent_main : ∀ n : ℕ, 4 ≤ n → n ≠ 6 →
    ∃ N : ℕ, Gonal n N ∧ ∀ k : ℕ, 3 ≤ k → k < n → ¬ Gonal k N := by
  intro n hn h6
  obtain ⟨x, M, hx, _, hav⟩ := avoidEarlier n hn h6 n le_rfl
  let m := x.toNat + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmx : (m : ℤ) = x + 1 := by
    dsimp [m]
    rw [Int.toNat_of_nonneg hx]
  let N := (n - 2) * (m.choose 2) + m
  have hchooseNat : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
  have hchoose : 2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    exact_mod_cast hchooseNat
  have hN : 2 * (N : ℤ) = twice n x := by
    dsimp [N, twice]
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)]
    linear_combination ((n : ℤ) - 2) * hchoose +
      (((n : ℤ) - 2) * ((m : ℤ) + x) + 2) * hmx
  refine ⟨N, ⟨m, hm, ?_⟩, ?_⟩
  · rw [hN, hmx]
    dsimp [twice]
    ring
  · intro k hk hkn hG
    obtain ⟨l, _, hl⟩ := hG
    have hs := hav 0 k hk hkn (2 * ((k : ℤ) - 2) * (l : ℤ) - ((k : ℤ) - 4))
    simp only [mul_zero, add_zero] at hs
    apply hs
    rw [← hN, hl]
    ring

namespace Shev
open OMA.S_oeis_a176948_c2

lemma gonal_self (k : ℕ) : Gonal k k := ⟨2, by norm_num, by push_cast; ring⟩

theorem hex_tri : ∀ N : ℕ, Gonal 6 N → Gonal 3 N := by
  rintro N ⟨m, hm, h⟩
  refine ⟨2 * m - 1, by omega, ?_⟩
  push_cast [show 1 ≤ 2 * m by omega]
  rw [h]; ring

lemma A_spec {x k : ℕ} (hk : 3 ≤ k) :
    A176774 x = k ↔ Gonal k x ∧ ∀ j : ℕ, 3 ≤ j → j < k → ¬ Gonal j x := by
  classical
  unfold A176774
  constructor
  · intro h
    split_ifs at h with he
    · rw [Nat.find_eq_iff] at h
      refine ⟨h.1.2, fun j hj hjk hg => h.2 j hjk ⟨hj, hg⟩⟩
    · omega
  · rintro ⟨hg, hmin⟩
    rw [dif_pos ⟨k, hk, hg⟩, Nat.find_eq_iff]
    refine ⟨⟨hk, hg⟩, fun j hjk ⟨hj, hgj⟩ => hmin j hj hjk hgj⟩

lemma A_le {x : ℕ} (hx : 3 ≤ x) : A176774 x ≤ x := by
  classical
  unfold A176774
  rw [dif_pos ⟨x, hx, gonal_self x⟩]
  exact Nat.find_min' _ ⟨hx, gonal_self x⟩

lemma a_spec {n x : ℕ} (hx : 3 ≤ x) :
    a n = x ↔ A176774 x = n ∧ ∀ y : ℕ, 3 ≤ y → y < x → A176774 y ≠ n := by
  classical
  unfold a
  constructor
  · intro h
    split_ifs at h with he
    · rw [Nat.find_eq_iff] at h
      exact ⟨h.1.2, fun y hy hyx hA => h.2 y hyx ⟨hy, hA⟩⟩
    · omega
  · rintro ⟨hA, hmin⟩
    rw [dif_pos ⟨x, hx, hA⟩, Nat.find_eq_iff]
    exact ⟨⟨hx, hA⟩, fun y hyx ⟨hy, hAy⟩ => hmin y hy hyx hAy⟩

/-- An odd prime `p` is not `k`-gonal for `3 ≤ k < p`. -/
lemma prime_not_gonal {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 3 ≤ k) (hkp : k < p) :
    ¬ Gonal k p := by
  rintro ⟨m, hm, h⟩
  have hq : ((m : ℤ) * (((k : ℤ) - 2) * ((m : ℤ) - 1) + 2)) = 2 * p := by rw [h]; ring
  obtain ⟨q, hqd⟩ : ∃ q : ℕ, (q : ℤ) = ((k : ℤ) - 2) * ((m : ℤ) - 1) + 2 :=
    ⟨(k - 2) * (m - 1) + 2, by push_cast [show 2 ≤ k by omega, hm]; ring⟩
  rw [← hqd] at hq
  have hN : m * q = 2 * p := by exact_mod_cast hq
  have hq2 : 2 ≤ q := by
    have : (2 : ℤ) ≤ q := by rw [hqd]; nlinarith
    exact_mod_cast this
  rcases (Nat.Prime.dvd_mul hp).mp (⟨2, by rw [hN]; ring⟩ : p ∣ m * q) with ⟨r, hr⟩ | ⟨s, hs⟩
  · subst hr
    have hrq : r * q = 2 := by
      have : p * (r * q) = p * 2 := by rw [← mul_assoc, hN]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hr1 : r = 1 := by
      rcases Nat.lt_or_ge r 2 with hr2 | hr2
      · interval_cases r <;> omega
      · nlinarith
    subst hr1
    have hq' : q = 2 := by omega
    subst hq'
    have : ((k : ℤ) - 2) * ((p : ℤ) * 1 - 1) = 0 := by push_cast at hqd; linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · omega
    · have : (p : ℤ) = 1 := by linarith
      omega
  · subst hs
    have this : m * s = 2 := by
      have : p * (m * s) = p * 2 := by rw [show p * (m * s) = m * (p * s) by ring, hN]; ring
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    have hm2 : m = 1 ∨ m = 2 := by
      rcases Nat.lt_or_ge m 3 with hm3 | hm3
      · omega
      · rcases Nat.eq_zero_or_pos s with h0 | h0
        · simp [h0] at this
        · nlinarith
    rcases hm2 with rfl | rfl
    · have : s = 2 := by omega
      subst this
      have : ((p * 2 : ℕ) : ℤ) = 2 := by rw [hqd]; push_cast; ring
      omega
    · have : s = 1 := by omega
      subst this
      have : ((p * 1 : ℕ) : ℤ) = k := by rw [hqd]; push_cast; ring
      omega

theorem a_prime : ∀ p : ℕ, p.Prime → 3 ≤ p → a p = p := by
  intro p hp hp3
  rw [a_spec hp3]
  refine ⟨(A_spec hp3).mpr ⟨gonal_self p, fun j hj hjp => prime_not_gonal hp hp3 hj hjp⟩, ?_⟩
  intro y hy hyp hA
  have := A_le hy
  omega

theorem one_zero (parent : ∀ n : ℕ, 4 ≤ n → n ≠ 6 →
      ∃ N : ℕ, Gonal n N ∧ ∀ k : ℕ, 3 ≤ k → k < n → ¬ Gonal k N) :
    ∀ n : ℕ, 3 ≤ n → (a n = 0 ↔ n = 6) := by
  classical
  intro n hn
  constructor
  · intro h0
    by_contra h6
    have big : ∀ N : ℕ, 4 ≤ n → Gonal n N → (∀ k : ℕ, 3 ≤ k → k < n → ¬ Gonal k N) → 3 ≤ N := by
      intro N hn4 hg hmin
      obtain ⟨m, hm, hmN⟩ := hg
      have hm' : (m : ℤ) ≥ 1 := by exact_mod_cast hm
      have hn' : (n : ℤ) ≥ 4 := by exact_mod_cast hn4
      have e : ((n : ℤ) - 2) * ((m : ℤ) - 1) * (m : ℤ) + 2 * (m : ℤ) = 2 * (N : ℤ) := by linarith
      have hpos : ((n : ℤ) - 2) * ((m : ℤ) - 1) ≥ 0 := by nlinarith
      by_contra hlt
      interval_cases N
      · push_cast at e; nlinarith
      · exact hmin 3 le_rfl (by omega) ⟨1, le_rfl, by norm_num⟩
      · push_cast at e
        rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | h3
        · norm_num at e
        · push_cast at e; linarith
        · have : (m : ℤ) ≥ 3 := by exact_mod_cast h3
          have : ((n : ℤ) - 2) * ((m : ℤ) - 1) ≥ 4 := by nlinarith
          nlinarith
    obtain ⟨N, hg, hmin, hN3⟩ : ∃ N : ℕ, Gonal n N ∧ (∀ k : ℕ, 3 ≤ k → k < n → ¬ Gonal k N) ∧
        3 ≤ N := by
      rcases Nat.lt_or_ge n 4 with h | h
      · obtain rfl : n = 3 := by omega
        exact ⟨3, gonal_self 3, fun k hk hk3 => by omega, le_rfl⟩
      · obtain ⟨N, hg, hmin⟩ := parent n h h6
        exact ⟨N, hg, hmin, big N h hg hmin⟩
    have hA : A176774 N = n := (A_spec hn).mpr ⟨hg, hmin⟩
    unfold a at h0
    rw [dif_pos ⟨N, hN3, hA⟩] at h0
    have := (Nat.find_spec (⟨N, hN3, hA⟩ : ∃ x : ℕ, 3 ≤ x ∧ A176774 x = n)).1
    omega
  · rintro rfl
    unfold a
    rw [dif_neg]
    rintro ⟨x, _, hx⟩
    obtain ⟨hg, hmin⟩ := (A_spec (by norm_num)).mp hx
    exact hmin 3 le_rfl (by norm_num) (hex_tri x hg)

end Shev

theorem OMA.solution : type_of% @OMA.S_oeis_a176948_c2.main :=
  ⟨parent_main, Shev.hex_tri, Shev.one_zero parent_main, Shev.a_prime⟩
