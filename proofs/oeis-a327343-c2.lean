import OMAStatements.S_oeis_a327343_c2
import Mathlib

/-!
Proof of Lang's comment in A327343.

Write `f(x, y) = x^2 - 3 M x y + y^2`; an ordered Markoff triple `(a, b, M)` gives the coprime solutions `(a, b)` and
`(b, a)` of `f = -M^2`.  For a coprime solution `(x, y)` take `u x + v y = 1`; the form `f` transformed by the
unimodular matrix with first column `(x, y)` is `[-M^2, B0, C0]` with `B0 = -2xv - 3M(xu - yv) + 2yu`.  Reducing
`B0` modulo `2 M^2` gives an element `B` of `rpapf M`, and `(B + 3M) x ≡ 2y (mod 2 M^2)`.
If two solutions `(x, y)`, `(x', y')` in `[1, M]^2` give the same `B`, then `M^2 ∣ x y' - x' y`, and
`|x y' - x' y| < M^2`, so `x y' = x' y` and the solutions are equal.  Hence two different ordered triples with
largest member `M ≥ 3` give at least three different elements of `rpapf M`.
Coprimality and the existence of an ordered triple come from Vieta descent.
-/

namespace A327343c2

open OMA.S_oeis_a327343_c2

/-! Vieta descent -/

/-- If `x ≤ y ≤ z` is a positive solution and the Vieta partner `3xy - z` of `z` is at least `z`, then `z = 1`. -/
lemma jump_aux (x y z : ℤ) (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) (h2 : 2 * z ≤ 3 * x * y) : z = 1 := by
  have h3 : 0 ≤ (z - y) * (3 * x * y - z - y) := mul_nonneg (by linarith) (by linarith)
  have h4 : (z - y) * (3 * x * y - z - y) = 2 * y ^ 2 + x ^ 2 - 3 * x * y ^ 2 := by
    linear_combination (-1 : ℤ) * h
  have hy0 : 0 < y := by linarith
  have hx1 : x = 1 := by
    by_contra hne
    have hx2 : 2 ≤ x := by omega
    nlinarith [mul_nonneg (show (0:ℤ) ≤ x - 2 by linarith) (sq_nonneg y),
      mul_nonneg (show (0:ℤ) ≤ y - x by linarith) (show (0:ℤ) ≤ y + x by linarith),
      mul_pos hy0 hy0]
  subst hx1
  have hy1 : y = 1 := by
    have : y ≤ 1 := by nlinarith
    omega
  subst hy1
  omega

lemma jump (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hxz : x ≤ z) (hyz : y ≤ z) (hz : 1 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) :
    ∃ z' : ℕ, 0 < z' ∧ z' < z ∧ z' + z = 3 * x * y ∧ x ^ 2 + y ^ 2 + z' ^ 2 = 3 * x * y * z' := by
  have hZ : (x:ℤ) ^ 2 + (y:ℤ) ^ 2 + (z:ℤ) ^ 2 = 3 * x * y * z := by exact_mod_cast h
  have h1 : 3 * x * y < 2 * z := by
    by_contra hcon0
    have hcon : 2 * z ≤ 3 * x * y := not_lt.1 hcon0
    have hcon' : 2 * (z:ℤ) ≤ 3 * x * y := by exact_mod_cast hcon
    rcases le_total x y with hxy | hxy
    · have h5 := jump_aux x y z (by exact_mod_cast hx) (by exact_mod_cast hxy) (by exact_mod_cast hyz)
        hZ hcon'
      omega
    · have h5 := jump_aux y x z (by exact_mod_cast hy) (by exact_mod_cast hxy) (by exact_mod_cast hxz)
        (by linarith) (by linarith)
      omega
  have h2 : z ≤ 3 * x * y := by
    by_contra hcon0
    have hcon : 3 * x * y < z := not_le.1 hcon0
    have h6 : 3 * x * y * z < z * z := Nat.mul_lt_mul_of_pos_right hcon (by omega)
    nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (y ^ 2)]
  obtain ⟨z', hz'⟩ : ∃ z' : ℕ, z' + z = 3 * x * y := ⟨3 * x * y - z, by omega⟩
  have e : (z':ℤ) = 3 * x * y - z := by
    have h7 := congrArg (Nat.cast : ℕ → ℤ) hz'
    push_cast at h7
    linarith
  have hE : x ^ 2 + y ^ 2 + z' ^ 2 = 3 * x * y * z' := by
    have h8 : (x:ℤ) ^ 2 + (y:ℤ) ^ 2 + (z':ℤ) ^ 2 = 3 * x * y * z' := by
      rw [e]
      linear_combination hZ
    exact_mod_cast h8
  refine ⟨z', ?_, by omega, hz', hE⟩
  rcases Nat.eq_zero_or_pos z' with h0 | h0
  · subst h0
    have hx2 : 0 < x ^ 2 := by positivity
    simp at hE
    omega
  · exact h0

theorem gcd3 : ∀ s x y z : ℕ, x + y + z = s → 0 < x → 0 < y → 0 < z →
    x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z → Nat.gcd x (Nat.gcd y z) = 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    have core : ∀ x y z : ℕ, x + y + z = s → 0 < x → 0 < y → 0 < z → x ≤ z → y ≤ z →
        x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z → Nat.gcd x (Nat.gcd y z) = 1 := by
      intro x y z hs hx hy hz hxz hyz h
      rcases Nat.lt_or_ge 1 z with hz1 | hz1
      · obtain ⟨z', hz'0, hz'lt, hz'e, hz'h⟩ := jump x y z hx hy hxz hyz hz1 h
        have hg := ih (x + y + z') (by omega) x y z' rfl hx hy hz'0 hz'h
        apply Nat.eq_one_of_dvd_one
        rw [← hg]
        have d1 : Nat.gcd x (Nat.gcd y z) ∣ x := Nat.gcd_dvd_left _ _
        have d2 : Nat.gcd x (Nat.gcd y z) ∣ y := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
        have d3 : Nat.gcd x (Nat.gcd y z) ∣ z := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
        have d4 : Nat.gcd x (Nat.gcd y z) ∣ z' := by
          have d5 : Nat.gcd x (Nat.gcd y z) ∣ z' + z := by
            rw [hz'e]
            exact Dvd.dvd.mul_left d2 _
          exact (Nat.dvd_add_iff_left d3).2 d5
        exact Nat.dvd_gcd d1 (Nat.dvd_gcd d2 d4)
      · have hx1 : x = 1 := by omega
        have hy1 : y = 1 := by omega
        subst hx1
        simp
    intro x y z hs hx hy hz h
    rcases le_total x z with hxz | hxz
    · rcases le_total y z with hyz | hyz
      · exact core x y z hs hx hy hz hxz hyz h
      · have h9 := core x z y (by omega) hx hz hy (by omega) hyz (by linarith)
        rwa [Nat.gcd_comm z y] at h9
    · rcases le_total y x with hyx | hyx
      · have h9 := core z y x (by omega) hz hy hx hxz hyx (by linarith)
        rw [Nat.gcd_comm y x, ← Nat.gcd_assoc, Nat.gcd_comm z x, Nat.gcd_assoc, Nat.gcd_comm z y] at h9
        exact h9
      · have h9 := core x z y (by omega) hx hz hy hyx (by omega) (by linarith)
        rwa [Nat.gcd_comm z y] at h9

lemma coprime_xy (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) : Nat.Coprime x y := by
  have hg := gcd3 (x + y + z) x y z rfl hx hy hz h
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpx : p ∣ x := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpy : p ∣ y := hpd.trans (Nat.gcd_dvd_right _ _)
  have hpz2 : p ∣ z ^ 2 := by
    have h1 : p ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [h]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hpy _) _
    have h2 : p ∣ x ^ 2 + y ^ 2 := dvd_add (Dvd.dvd.pow hpx two_ne_zero) (Dvd.dvd.pow hpy two_ne_zero)
    exact (Nat.dvd_add_iff_right h2).2 h1
  have hpz : p ∣ z := hp.dvd_of_dvd_pow hpz2
  have h3 : p ∣ 1 := by
    rw [← hg]
    exact Nat.dvd_gcd hpx (Nat.dvd_gcd hpy hpz)
  exact hp.one_lt.ne' (Nat.dvd_one.1 h3)

/-- ordered triples with largest member `M` -/
def Trip (M a b : ℕ) : Prop := 0 < a ∧ a ≤ b ∧ b ≤ M ∧ a ^ 2 + b ^ 2 + M ^ 2 = 3 * a * b * M

theorem exists_trip (M : ℕ) (hM : 0 < M) : ∀ s x y : ℕ, x + y = s → 0 < x → 0 < y →
    x ^ 2 + y ^ 2 + M ^ 2 = 3 * x * y * M → ∃ a b, Trip M a b := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    have core : ∀ x y : ℕ, x + y = s → 0 < x → 0 < y → x ≤ y →
        x ^ 2 + y ^ 2 + M ^ 2 = 3 * x * y * M → ∃ a b, Trip M a b := by
      intro x y hs hx hy hxy h
      rcases Nat.lt_or_ge M y with hMy | hMy
      · obtain ⟨y', hy'0, hy'lt, hy'e, hy'h⟩ := jump x M y hx hM hxy hMy.le (by omega) (by linarith)
        exact ih (x + y') (by omega) x y' rfl hx hy'0 (by linarith)
      · exact ⟨x, y, hx, hxy, hMy, h⟩
    intro x y hs hx hy h
    rcases le_total x y with hxy | hxy
    · exact core x y hs hx hy hxy h
    · exact core y x (by omega) hy hx hxy (by linarith)

lemma markoff_pair (M : ℕ) (h : IsMarkoff M) :
    0 < M ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 + M ^ 2 = 3 * x * y * M := by
  obtain ⟨x, y, z, hx, hy, hz, he, hm⟩ := h
  rcases hm with rfl | rfl | rfl
  · exact ⟨hx, y, z, hy, hz, by linarith⟩
  · exact ⟨hy, x, z, hx, hz, by linarith⟩
  · exact ⟨hz, x, y, hx, hy, he⟩

/-! The form attached to a coprime solution -/

lemma exists_B (M x y : ℕ) (hM : 0 < M) (h : x ^ 2 + y ^ 2 + M ^ 2 = 3 * x * y * M)
    (hc : Nat.Coprime x y) :
    ∃ B : ℕ, B ∈ rpapf M ∧ ∃ w : ℤ, ((B : ℤ) + 3 * M) * x = 2 * y + 2 * (M : ℤ) ^ 2 * w := by
  have hZ : (x:ℤ) ^ 2 - 3 * M * x * y + (y:ℤ) ^ 2 + (M:ℤ) ^ 2 = 0 := by
    have h1 : (x:ℤ) ^ 2 + (y:ℤ) ^ 2 + (M:ℤ) ^ 2 = 3 * x * y * M := by exact_mod_cast h
    linarith
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hc
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℤ, B0 = -2 * x * v - 3 * M * (x * u - y * v) + 2 * y * u := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℤ, C0 = v ^ 2 + 3 * M * v * u + u ^ 2 := ⟨_, rfl⟩
  have I1 : B0 ^ 2 + 4 * (M:ℤ) ^ 2 * C0 - 9 * (M:ℤ) ^ 2 + 4 = 0 := by
    rw [hB0, hC0]
    linear_combination (9 * (M:ℤ) ^ 2 * u * x + 9 * (M:ℤ) ^ 2 * v * y + 9 * (M:ℤ) ^ 2 - 4 * u * x
      - 4 * v * y - 4) * huv + (12 * (M:ℤ) * u * v + 4 * u ^ 2 + 4 * v ^ 2) * hZ
  have I2 : (B0 + 3 * M) * x = 2 * y + 2 * (M:ℤ) ^ 2 * v := by
    rw [hB0]
    linear_combination (-3 * (M:ℤ) * x + 2 * y) * huv + (-2 * v) * hZ
  have I4 : -(M:ℤ) ^ 2 * u ^ 2 - B0 * u * y + C0 * (y:ℤ) ^ 2 = 1 := by
    rw [hB0, hC0]
    linear_combination (u * x + v * y + 1) * huv + (-u ^ 2) * hZ
  have hN : (0:ℤ) < 2 * (M:ℤ) ^ 2 := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = B0 / (2 * (M:ℤ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Bz, hBz⟩ : ∃ Bz : ℤ, Bz = B0 % (2 * (M:ℤ) ^ 2) := ⟨_, rfl⟩
  have hBz0 : 0 ≤ Bz := by rw [hBz]; exact Int.emod_nonneg _ hN.ne'
  have hBzlt : Bz < 2 * (M:ℤ) ^ 2 := by rw [hBz]; exact Int.emod_lt_of_pos _ hN
  have hdiv : 2 * (M:ℤ) ^ 2 * q + Bz = B0 := by rw [hq, hBz]; exact Int.mul_ediv_add_emod _ _
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B:ℤ) = Bz := ⟨Bz.toNat, Int.toNat_of_nonneg hBz0⟩
  have hBq : (B:ℤ) = B0 - 2 * (M:ℤ) ^ 2 * q := by rw [hB]; linarith
  obtain ⟨C, hC⟩ : ∃ C : ℤ, C = -C0 - q * B0 + (M:ℤ) ^ 2 * q ^ 2 := ⟨_, rfl⟩
  have hCeq : (B:ℤ) ^ 2 + 4 - 9 * (M:ℤ) ^ 2 = 4 * (M:ℤ) ^ 2 * C := by
    rw [hBq, hC]
    linear_combination I1
  refine ⟨B, ?_, v - q * x, ?_⟩
  · unfold rpapf
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ⟨C, hCeq⟩, ?_⟩
    · have h2 : (B:ℤ) < 2 * (M:ℤ) ^ 2 := by rw [hB]; exact hBzlt
      exact_mod_cast h2
    · have h4M : 4 * (M:ℤ) ^ 2 ≠ 0 := by positivity
      rw [Int.ediv_eq_of_eq_mul_right h4M hCeq]
      apply Nat.eq_one_of_dvd_one
      have hg1 : ((Nat.gcd (M ^ 2) (Nat.gcd B C.natAbs) : ℕ) : ℤ) ∣ (M:ℤ) ^ 2 := by
        have h5 : ((Nat.gcd (M ^ 2) (Nat.gcd B C.natAbs) : ℕ) : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
        simpa using h5
      have hg2 : ((Nat.gcd (M ^ 2) (Nat.gcd B C.natAbs) : ℕ) : ℤ) ∣ (B:ℤ) :=
        Int.natCast_dvd_natCast.2 ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
      have hg3 : ((Nat.gcd (M ^ 2) (Nat.gcd B C.natAbs) : ℕ) : ℤ) ∣ C :=
        Int.natCast_dvd.2 ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
      have hg4 : ((Nat.gcd (M ^ 2) (Nat.gcd B C.natAbs) : ℕ) : ℤ) ∣ B0 := by
        have e1 : B0 = (B:ℤ) + (2 * q) * (M:ℤ) ^ 2 := by linarith
        rw [e1]
        exact dvd_add hg2 (Dvd.dvd.mul_left hg1 _)
      have hg5 : ((Nat.gcd (M ^ 2) (Nat.gcd B C.natAbs) : ℕ) : ℤ) ∣ C0 := by
        have e1 : C0 = (-1) * C + ((-q) * B0 + q ^ 2 * (M:ℤ) ^ 2) := by rw [hC]; ring
        rw [e1]
        exact dvd_add (Dvd.dvd.mul_left hg3 _) (dvd_add (Dvd.dvd.mul_left hg4 _) (Dvd.dvd.mul_left hg1 _))
      have hg6 : ((Nat.gcd (M ^ 2) (Nat.gcd B C.natAbs) : ℕ) : ℤ) ∣ 1 := by
        have e1 : (1:ℤ) = (-u ^ 2) * (M:ℤ) ^ 2 + ((-(u * y)) * B0 + (y:ℤ) ^ 2 * C0) := by
          rw [← I4]; ring
        rw [e1]
        exact dvd_add (Dvd.dvd.mul_left hg1 _) (dvd_add (Dvd.dvd.mul_left hg4 _) (Dvd.dvd.mul_left hg5 _))
      exact Int.natCast_dvd_natCast.1 (by exact_mod_cast hg6)
  · rw [hBq]
    linear_combination I2

lemma inj (M x y x' y' B : ℕ) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hxM : x ≤ M) (hyM : y ≤ M) (hx'M : x' ≤ M) (hy'M : y' ≤ M)
    (hc : Nat.Coprime x y) (hc' : Nat.Coprime x' y')
    (h1 : ∃ w : ℤ, ((B : ℤ) + 3 * M) * x = 2 * y + 2 * (M : ℤ) ^ 2 * w)
    (h2 : ∃ w : ℤ, ((B : ℤ) + 3 * M) * x' = 2 * y' + 2 * (M : ℤ) ^ 2 * w) : x = x' ∧ y = y' := by
  obtain ⟨w, hw⟩ := h1
  obtain ⟨w', hw'⟩ := h2
  have key2 : 2 * ((x:ℤ) * y' - x' * y) = 2 * ((M:ℤ) ^ 2 * (x' * w - x * w')) := by
    linear_combination (x':ℤ) * hw - (x:ℤ) * hw'
  have key : (x:ℤ) * y' - x' * y = (M:ℤ) ^ 2 * (x' * w - x * w') := by linarith
  have zx : (1:ℤ) ≤ x := by exact_mod_cast hx
  have zy : (1:ℤ) ≤ y := by exact_mod_cast hy
  have zx' : (1:ℤ) ≤ x' := by exact_mod_cast hx'
  have zy' : (1:ℤ) ≤ y' := by exact_mod_cast hy'
  have zxM : (x:ℤ) ≤ M := by exact_mod_cast hxM
  have zyM : (y:ℤ) ≤ M := by exact_mod_cast hyM
  have zx'M : (x':ℤ) ≤ M := by exact_mod_cast hx'M
  have zy'M : (y':ℤ) ≤ M := by exact_mod_cast hy'M
  have hb1 : (x:ℤ) * y' ≤ (M:ℤ) ^ 2 := by nlinarith
  have hb2 : (1:ℤ) ≤ x' * y := by nlinarith
  have hb3 : (x':ℤ) * y ≤ (M:ℤ) ^ 2 := by nlinarith
  have hb4 : (1:ℤ) ≤ x * y' := by nlinarith
  have hMpos : (0:ℤ) < (M:ℤ) ^ 2 := by nlinarith
  have ht : (x':ℤ) * w - x * w' = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h5 : (x':ℤ) * w - x * w' ≤ -1 := by omega
      nlinarith
    · have h5 : 1 ≤ (x':ℤ) * w - x * w' := by omega
      nlinarith
  have e : x * y' = x' * y := by
    have h6 : (x:ℤ) * y' = x' * y := by
      rw [ht] at key
      linarith
    exact_mod_cast h6
  have d1 : x ∣ x' := hc.dvd_of_dvd_mul_right (Dvd.intro y' e)
  have d2 : x' ∣ x := hc'.dvd_of_dvd_mul_right (Dvd.intro y e.symm)
  have hxx : x = x' := Nat.dvd_antisymm d1 d2
  refine ⟨hxx, ?_⟩
  subst hxx
  exact (Nat.eq_of_mul_eq_mul_left hx e).symm

/-! Assembling -/

theorem uniq (M : ℕ) (hM : IsMarkoff M) (hcard : (rpapf M).card ≤ 2) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ M ∧ p.1 ^ 2 + p.2 ^ 2 + M ^ 2 = 3 * p.1 * p.2 * M := by
  obtain ⟨hM0, x, y, hx, hy, hxy⟩ := markoff_pair M hM
  obtain ⟨a, b, hab⟩ := exists_trip M hM0 (x + y) x y rfl hx hy hxy
  refine ⟨(a, b), hab, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hab', hb'M, he'⟩
  obtain ⟨ha, hab1, hbM, he⟩ := hab
  dsimp only at ha' hab' hb'M he'
  by_contra hne
  have hb : 0 < b := by omega
  have hb' : 0 < b' := by omega
  have hcop : Nat.Coprime a b := coprime_xy a b M ha hb hM0 he
  have hcop' : Nat.Coprime a' b' := coprime_xy a' b' M ha' hb' hM0 he'
  have hM3 : 3 ≤ M := by
    by_contra hM2
    have hM2' : M ≤ 2 := by omega
    interval_cases M
    · exact hne (by rw [Prod.mk.injEq]; constructor <;> omega)
    · interval_cases b <;> interval_cases a <;> interval_cases b' <;> interval_cases a' <;> simp_all
  have hlt : a < b := by
    rcases Nat.lt_or_ge a b with h | h
    · exact h
    · exfalso
      have hab2 : a = b := by omega
      subst hab2
      have ha1 : a = 1 := (Nat.coprime_self a).1 hcop
      subst ha1
      nlinarith
  have hlt' : a' < b' := by
    rcases Nat.lt_or_ge a' b' with h | h
    · exact h
    · exfalso
      have hab2 : a' = b' := by omega
      subst hab2
      have ha1 : a' = 1 := (Nat.coprime_self a').1 hcop'
      subst ha1
      nlinarith
  obtain ⟨B1, hB1, hw1⟩ := exists_B M a b hM0 he hcop
  obtain ⟨B2, hB2, hw2⟩ := exists_B M b a hM0 (by linarith) hcop.symm
  obtain ⟨B3, hB3, hw3⟩ := exists_B M a' b' hM0 he' hcop'
  have h12 : B1 ≠ B2 := by
    intro h
    subst h
    have h5 := inj M a b b a B1 ha hb hb ha (by omega) hbM hbM (by omega) hcop hcop.symm hw1 hw2
    omega
  have h13 : B1 ≠ B3 := by
    intro h
    subst h
    have h5 := inj M a b a' b' B1 ha hb ha' hb' (by omega) hbM (by omega) hb'M hcop hcop' hw1 hw3
    exact hne (by rw [Prod.mk.injEq]; exact ⟨h5.1.symm, h5.2.symm⟩)
  have h23 : B2 ≠ B3 := by
    intro h
    subst h
    have h5 := inj M b a a' b' B2 hb ha ha' hb' hbM (by omega) (by omega) hb'M hcop.symm hcop' hw2 hw3
    omega
  have hsub : ({B1, B2, B3} : Finset ℕ) ⊆ rpapf M := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have h3 : ({B1, B2, B3} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨B1, B2, B3, h12, h13, h23, rfl⟩
  have h4 := Finset.card_le_card hsub
  omega

lemma nth_cases (n : ℕ) : IsMarkoff (m n) ∨ m n = 0 := by
  unfold m
  rcases ({k | IsMarkoff k} : Set ℕ).finite_or_infinite with hf | hi
  · rcases Nat.lt_or_ge (n - 1) hf.toFinset.card with h | h
    · exact Or.inl (Nat.nth_mem_of_lt_card hf h)
    · exact Or.inr (Nat.nth_of_card_le hf h)
  · exact Or.inl (Nat.nth_mem_of_infinite hi _)

end A327343c2

theorem OMA.solution : type_of% @OMA.S_oeis_a327343_c2.main := by
  intro n hn ha
  unfold OMA.S_oeis_a327343_c2.a at ha
  rcases A327343c2.nth_cases n with h | h
  · exact A327343c2.uniq (OMA.S_oeis_a327343_c2.m n) h (by omega)
  · exfalso
    rw [h] at ha
    simp [OMA.S_oeis_a327343_c2.rpapf] at ha
