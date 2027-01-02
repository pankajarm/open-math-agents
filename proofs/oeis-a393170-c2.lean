import OMAStatements.S_oeis_a393170_c2
import Mathlib

/-!
Proof of oeis-a393170-c2.

Part (i), the earlier statement, is the merged proof on upstream main
(proofs/oeis-a393170.lean), copied unchanged except for four things, all of them disclosed here:
it is placed in the namespace ParentMod2 of this file; its own import lines are stripped as the
checker requires; the declaration credited on main under the name OMA.solution is renamed
parent_main and its type written out, since the module of the earlier statement is not imported
here; and in its antidiagonal step one lemma name, Finset.mem_antidiagonal, is spelt
Finset.HasAntidiagonal.mem_antidiagonal, which is the name the library in this checker carries,
the copied spelling making that one simp call fail with no progress. No tactic, step or
mathematical content of the copied proof is altered. That proof file
carries no attribution or licence line, so none is reproduced; the credits are in the statement
file. The copied argument reduces the series mod 2, shows A^2 = A - X holds there, and reads the
support off by halving an even degree at each step.

Part (ii) is proved here over the integers mod 4, and shares no lemma with part (i): every
declaration of the copied block is a statement about the field with two elements, and the copied
block contains no numeral 4 at all. The argument has three stages.

First, mod 4 the defining relation no longer gives two inverse series but four, since the
coefficient n only matters mod 4. Write E(r) for the inverse of A - r*X. The relation gives
coeff n (E (n mod 4)) = 0, so E 0 is known to vanish only on the multiples of 4 and E 1 only on
the degrees congruent to 1. The resolvent identity E u - E v = (u - v) * X * E u * E v, applied to
the pairs (E 0, E 2) and (E 1, E 3), recovers the other halves: the correction term carries a
factor 2, so it depends only on the reduction mod 2, where E 0 and E 2 agree and so do E 1 and
E 3, and where a square is the Frobenius twist, hence supported on even degrees. For E 0 this is
immediate; for E 1 it is a strong induction, the degree congruent to 3 mod 4 being reduced to the
odd degree half as large. Once E 0 vanishes on all positive even degrees and E 1 on all odd ones,
the antidiagonal argument of the copied proof gives E 0 + X * E 1 = 1 over the integers mod 4, and
multiplying out gives A^2 = A - X + 2*X*A there. This is where part (ii) departs from part (i):
the copied proof only needs, and only proves, the two inverse series and the equation A^2 = A - X
with the term 2*X*A absent because 2 is 0 in characteristic two.

Second, the equation A^2 = A - X + 2*X*A has exactly one solution with constant term 1, because
the difference of two solutions D satisfies D * (A + B - 1 - 2*X) = 0 with the second factor a
unit. So it is enough to exhibit one solution, and the explicit series 1 + P + 2*V does it, where
P has coefficient 1 exactly in the degrees that are powers of 2 and V has coefficient 1 exactly in
the degrees that are powers of 2 at least 4 or twice a sum of two distinct powers of 2. Since 4 is
0 in this ring, the square of 1 + P + 2*V depends only on P, and verifying the equation comes down
to the coefficient identity P^2 + P = 2*V + X + 2*X*P.

Third, that identity is where the sums of two distinct powers of two enter. The coefficient of
x^n in P^2 counts the ordered pairs of powers of 2 with sum n, and a natural number has at most one
representation as an unordered sum of two powers of 2 (proved here by splitting off the smaller
power and cancelling an odd cofactor), so the count is 1 when n is twice a power of 2, 2 when n is
a sum of two distinct powers of 2, and 0 otherwise. The identity then reduces to a case analysis
on whether n is a power of 2, a sum of two distinct powers of 2, or neither. Reading the
coefficients of 1 + P + 2*V off finally gives that a(n) is congruent to 2 mod 4 exactly when n is
twice a sum of two distinct powers of 2, which transfers back to the integers through the
reduction map.
-/

namespace ParentMod2

open PowerSeries
abbrev S := PowerSeries (ZMod 2)

-- In characteristic two A² = A - X characterizes the desired support
-- in positive degrees, by halving an even degree at each step.
theorem support {A : S} (h : A^2 = A-X) (n : ℕ) (p : 0<n) :
    coeff n A = 1 ↔ ∃ k : ℕ, n=2^k := by
  have sq : expand 2 (by decide) A = A^2 := by
    simpa only [ZMod.frobenius_zmod,MvPowerSeries.map_id,RingHom.id_apply,expand] using
      (MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=ZMod 2) 2 (by decide) (f:=A))
  have t : A=expand 2 (by decide) A + X := (sub_eq_iff_eq_add.mp (sq.trans h).symm)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := congrArg (coeff n) t
    rw [map_add,coeff_expand,coeff_X] at e
    by_cases l : n=1
    · subst n; exact iff_of_true (by simpa using e) ⟨0,rfl⟩
    rw [if_neg l,add_zero] at e
    by_cases d : 2 ∣ n
    · rw [if_pos d] at e
      rw [e]
      have t₁ := ih (n/2) (by omega) (by omega)
      refine t₁.trans ?_
      constructor
      · rintro ⟨k,w⟩; exact ⟨k+1,by rw [pow_succ]; omega⟩
      · rintro ⟨_|k,w⟩
        · simp [l] at w
        rw [pow_succ] at w; exact ⟨k,by omega⟩
    · rw [if_neg d] at e
      rw [e]
      constructor
      · intro z; contradiction
      rintro ⟨_|k,w⟩
      · simp [l] at w
      rw [pow_succ] at w
      omega

theorem parent_main :
    ∀ A : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 1 →
      (∀ n : ℕ, 1 ≤ n →
        PowerSeries.coeff n (Ring.inverse (A - (n : PowerSeries ℤ) * PowerSeries.X)) = 0) →
      ∀ n : ℕ, 1 ≤ n → (Odd (PowerSeries.coeff n A) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  intro F c z
  let φ := map (Int.castRingHom (ZMod 2))
  let A : S := φ F
  let B := Ring.inverse A
  let D := Ring.inverse (A-X)
  have c0 : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff,c,map_one]
  have u : IsUnit A := isUnit_iff_constantCoeff.mpr (by simp [c0])
  have v : IsUnit (A-X) := isUnit_iff_constantCoeff.mpr (by simp [c0])
  have b : A * B = 1 := Ring.mul_inverse_cancel _ u
  have d : (A-X)*D = 1 := Ring.mul_inverse_cancel _ v
  have zero (n : ℕ) (l : 0<n) : coeff n (if Even n then B else D)=0 := by
    have unit : IsUnit (F-(n:PowerSeries ℤ)*X) :=
      isUnit_iff_constantCoeff.mpr (by simp [c])
    let g := Ring.inverse (F-(n:PowerSeries ℤ)*X)
    have y := congrArg φ (Ring.mul_inverse_cancel _ unit)
    rw [map_mul,map_sub,map_mul,map_natCast,map_X,map_one] at y
    have eq : (if Even n then B else D)=φ g := by
      rcases Nat.even_or_odd n with i|i
      · rw [if_pos i]
        have t := congrArg (C (R:=ZMod 2)) i.natCast_zmod_two
        rw [map_natCast,map_zero] at t
        rw [t,zero_mul,sub_zero] at y
        exact u.mul_left_cancel (b.trans y.symm)
      · rw [if_neg (Nat.not_even_iff_odd.mpr i)]
        have t := congrArg (C (R:=ZMod 2)) i.natCast_zmod_two
        rw [map_natCast,map_one] at t
        rw [t,one_mul] at y
        exact v.mul_left_cancel (d.trans y.symm)
    rw [eq,coeff_map,z n l,map_zero]
  have b0 : coeff 0 B = 1 := by
    have h := congrArg constantCoeff b
    simpa [c0,coeff_zero_eq_constantCoeff] using h
  -- B is one plus an odd series, D is even. Thus the even part
  -- of B*D is D, and the resolvent identity gives B = 1 + X*D.
  have even (n : ℕ) (p : Even n) : coeff n (B*D) = coeff n D := by
    rw [coeff_mul,Finset.sum_eq_single (0,n)]
    · simp [b0]
    · rintro ⟨i,j⟩ m ne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at m
      simp only [ne_eq, Prod.mk.injEq] at ne
      by_cases t : Even i
      · have q := zero i (by omega)
        rw [if_pos t] at q
        simp [q]
      · have r : ¬Even j := by simp only [Nat.even_iff] at p t ⊢; omega
        have q := zero j (by simp only [Nat.even_iff] at r; omega)
        rw [if_neg r] at q
        simp [q]
    · simp
  have id : B + X*D = 1 := by
    have eq : B + X*(B*D) = D := by
      calc
        _ = B*((A-X)*D) + X*(B*D) := by rw [d,mul_one]
        _ = A*B*D := by ring
        _ = D := by rw [b,one_mul]
    ext (_|n)
    · simpa using b0
    rw [map_add,coeff_succ_X_mul,coeff_one]
    have h := zero (n+1) (by omega)
    by_cases e : Even n
    · rw [if_neg (by simp only [Nat.even_iff] at e ⊢; omega)] at h
      have q := congrArg (coeff (n+1)) eq
      rwa [map_add,coeff_succ_X_mul,even n e,h] at q
    · rw [if_pos (by simp only [Nat.even_iff] at e ⊢; omega)] at h
      have q := zero n (by simp only [Nat.even_iff] at e; omega)
      rw [if_neg e] at q
      simp [q,h]
  have two : (2:S)=0 := by
    rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2)=0 by decide,map_zero]
  have t : A^2 = A-X := by
    calc
      _ = A*(A-X) + A*X := by ring
      _ = A*(A-X)*(B+X*D) + A*X := by rw [id,mul_one]
      _ = (A-X)*(A*B) + A*X*((A-X)*D) + A*X := by ring
      _ = A-X := by rw [b,d,mul_one,mul_one,add_assoc,← two_mul,two,zero_mul,add_zero]
  intro n p
  rw [← ZMod.intCast_eq_one_iff_odd, ← support t n p]
  simp [A,φ]

end ParentMod2

namespace OeisA393170C2Mod4

open PowerSeries

open scoped Classical

abbrev T := PowerSeries (ZMod 4)
abbrev S2 := PowerSeries (ZMod 2)
abbrev rho : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)

/-- In characteristic two a square is the Frobenius twist, so it lives on the even degrees. -/
theorem sq2 (f : S2) (n : ℕ) : coeff n (f * f) = if 2 ∣ n then coeff (n / 2) f else 0 := by
  have sq : expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply, expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
  rw [← pow_two, ← sq, coeff_expand]

/-- Doubling in the integers mod 4 only sees the residue mod 2. -/
theorem vanish (x : ZMod 4) (h : rho x = 0) : 2 * x = 0 := by revert h; revert x; decide

theorem map_inverse {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : R)
    (hu : IsUnit u) (hv : IsUnit (f u)) : f (Ring.inverse u) = Ring.inverse (f u) := by
  have h1 : f u * f (Ring.inverse u) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  exact hv.mul_left_cancel (h1.trans (Ring.mul_inverse_cancel _ hv).symm)

/-- The resolvent identity for the inverses of two units. -/
theorem resolvent {R : Type} [CommRing R] (u v : PowerSeries R) (hu : IsUnit u) (hv : IsUnit v) :
    Ring.inverse u - Ring.inverse v = Ring.inverse u * Ring.inverse v * (v - u) := by
  calc Ring.inverse u - Ring.inverse v
      = Ring.inverse u * (v * Ring.inverse v) - u * Ring.inverse u * Ring.inverse v := by
        rw [Ring.mul_inverse_cancel _ hu, Ring.mul_inverse_cancel _ hv]; ring
    _ = Ring.inverse u * Ring.inverse v * (v - u) := by ring

/-- Stage one: the defining relation forces the quadratic equation over the integers mod 4. -/
theorem key4 (A : T) (c : constantCoeff A = 1)
    (z : ∀ n : ℕ, 1 ≤ n → coeff n (Ring.inverse (A - (n : T) * X)) = 0) :
    A ^ 2 = A - X + 2 * X * A := by
  have hcast : ∀ n r : ℕ, n % 4 = r → ((n : ZMod 4)) = ((r : ZMod 4)) := by
    intro n r h; rw [← ZMod.natCast_mod n 4, h]
  have hz : ∀ n r : ℕ, 1 ≤ n → n % 4 = r → coeff n (Ring.inverse (A - (r : T) * X)) = 0 := by
    intro n r h1 h4
    have hc : ((n : T)) = ((r : T)) := by
      rw [← map_natCast (C : ZMod 4 →+* T) n, ← map_natCast (C : ZMod 4 →+* T) r, hcast n r h4]
    rw [← hc]; exact z n h1
  have cc : ∀ r : T, constantCoeff (A - r * X) = 1 := by intro r; simp [c]
  have huA : IsUnit A := isUnit_iff_constantCoeff.mpr (by rw [c]; exact isUnit_one)
  have hunit : ∀ r : T, IsUnit (A - r * X) :=
    fun r => isUnit_iff_constantCoeff.mpr (by rw [cc r]; exact isUnit_one)
  have huX : IsUnit (A - X) := by have := hunit 1; rwa [one_mul] at this
  have e0 : ∀ n : ℕ, 1 ≤ n → n % 4 = 0 → coeff n (Ring.inverse A) = 0 := by
    intro n h1 h4; simpa using hz n 0 h1 h4
  have e1 : ∀ n : ℕ, n % 4 = 1 → coeff n (Ring.inverse (A - X)) = 0 := by
    intro n h4; simpa using hz n 1 (by omega) h4
  have e2 : ∀ n : ℕ, n % 4 = 2 → coeff n (Ring.inverse (A - 2 * X)) = 0 := by
    intro n h4; simpa using hz n 2 (by omega) h4
  have e3 : ∀ n : ℕ, n % 4 = 3 → coeff n (Ring.inverse (A - 3 * X)) = 0 := by
    intro n h4; simpa using hz n 3 (by omega) h4
  -- reduction to characteristic two
  have two2 : (2 : S2) = 0 := by
    rw [← map_ofNat (C : ZMod 2 →+* S2) 2, show ((2 : ZMod 2)) = 0 from by decide, map_zero]
  have three2 : (3 : S2) = 1 := by
    rw [← map_ofNat (C : ZMod 2 →+* S2) 3, show ((3 : ZMod 2)) = 1 from by decide, map_one]
  have mc : constantCoeff (map rho A) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, c, map_one]
  have mAu : IsUnit (map rho A) := isUnit_iff_constantCoeff.mpr (by rw [mc]; exact isUnit_one)
  have hD1 : map rho (A - X) = map rho A - X := by rw [map_sub, map_X]
  have hG2 : map rho (A - 2 * X) = map rho A := by
    rw [map_sub, map_mul, map_ofNat, two2, zero_mul, sub_zero]
  have hH3 : map rho (A - 3 * X) = map rho A - X := by
    rw [map_sub, map_mul, map_ofNat, three2, one_mul, map_X]
  have mXu : IsUnit (map rho A - X) := isUnit_iff_constantCoeff.mpr (by
    rw [show constantCoeff (map rho A - X) = 1 by simp [mc]]; exact isUnit_one)
  have mIA : map rho (Ring.inverse A) = Ring.inverse (map rho A) := map_inverse _ _ huA mAu
  have mIG : map rho (Ring.inverse (A - 2 * X)) = Ring.inverse (map rho A) := by
    rw [map_inverse _ _ (hunit 2) (by rw [hG2]; exact mAu), hG2]
  have mID : map rho (Ring.inverse (A - X)) = Ring.inverse (map rho A - X) := by
    rw [map_inverse _ _ huX (by rw [hD1]; exact mXu), hD1]
  have mIH : map rho (Ring.inverse (A - 3 * X)) = Ring.inverse (map rho A - X) := by
    rw [map_inverse _ _ (hunit 3) (by rw [hH3]; exact mXu), hH3]
  have cC2 : (C (2 : ZMod 4) : T) = 2 := map_ofNat C 2
  -- the inverse of A vanishes at every even positive degree
  have ex2 : ∀ n : ℕ, n % 4 = 2 → coeff n (Ring.inverse A) = 0 := by
    intro n h4
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hres : Ring.inverse A - Ring.inverse (A - 2 * X)
        = -(C (2 : ZMod 4) * (X * (Ring.inverse A * Ring.inverse (A - 2 * X)))) := by
      rw [resolvent A (A - 2 * X) huA (hunit 2), cC2]; ring
    have hc := congrArg (coeff (m + 1)) hres
    rw [map_sub, map_neg, coeff_C_mul, coeff_succ_X_mul, e2 (m + 1) h4] at hc
    have hv : 2 * coeff m (Ring.inverse A * Ring.inverse (A - 2 * X)) = 0 := by
      refine vanish _ ?_
      rw [← coeff_map, map_mul, mIA, mIG, sq2, if_neg (by omega)]
    rw [hv] at hc
    simpa using hc
  have hBe : ∀ n : ℕ, 0 < n → Even n → coeff n (Ring.inverse A) = 0 := by
    intro n hn he
    rw [Nat.even_iff] at he
    rcases (show n % 4 = 0 ∨ n % 4 = 2 by omega) with h | h
    · exact e0 n hn h
    · exact ex2 n h
  -- the inverse of A - X vanishes at every odd degree
  have hDo : ∀ n : ℕ, ¬ Even n → coeff n (Ring.inverse (A - X)) = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ho
      rw [Nat.not_even_iff] at ho
      rcases (show n % 4 = 1 ∨ n % 4 = 3 by omega) with h4 | h4
      · exact e1 n h4
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hres : Ring.inverse (A - X) - Ring.inverse (A - 3 * X)
            = -(C (2 : ZMod 4) * (X * (Ring.inverse (A - X) * Ring.inverse (A - 3 * X)))) := by
          rw [resolvent (A - X) (A - 3 * X) huX (hunit 3), cC2]; ring
        have hc := congrArg (coeff (m + 1)) hres
        rw [map_sub, map_neg, coeff_C_mul, coeff_succ_X_mul, e3 (m + 1) h4] at hc
        have hhalf : coeff (m / 2) (Ring.inverse (A - X)) = 0 := by
          refine ih (m / 2) (by omega) ?_
          rw [Nat.not_even_iff]; omega
        have hv : 2 * coeff m (Ring.inverse (A - X) * Ring.inverse (A - 3 * X)) = 0 := by
          refine vanish _ ?_
          rw [← coeff_map, map_mul, mID, mIH, sq2, if_pos (by omega), ← mID, coeff_map, hhalf,
            map_zero]
        rw [hv] at hc
        simpa using hc
  have b : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel _ huA
  have d : (A - X) * Ring.inverse (A - X) = 1 := Ring.mul_inverse_cancel _ huX
  have b0 : coeff 0 (Ring.inverse A) = 1 := by
    have h := congrArg constantCoeff b
    simpa [c, coeff_zero_eq_constantCoeff] using h
  have zer : ∀ n : ℕ, 0 < n →
      coeff n (if Even n then Ring.inverse A else Ring.inverse (A - X)) = 0 := by
    intro n hn
    by_cases h : Even n
    · rw [if_pos h]; exact hBe n hn h
    · rw [if_neg h]; exact hDo n h
  set B := Ring.inverse A with hBdef
  set D := Ring.inverse (A - X) with hDdef
  have even' : ∀ n : ℕ, Even n → coeff n (B * D) = coeff n D := by
    intro n p
    rw [coeff_mul, Finset.sum_eq_single (0, n)]
    · simp [b0]
    · rintro ⟨i, j⟩ m ne
      replace m : i + j = n := by simpa using m
      have ne' : ¬ (i = 0 ∧ j = n) := fun h => ne (by simp [h.1, h.2])
      by_cases t : Even i
      · have q := zer i (by omega)
        rw [if_pos t] at q
        simp [q]
      · have r : ¬Even j := by simp only [Nat.even_iff] at p t ⊢; omega
        have q := zer j (by simp only [Nat.even_iff] at r; omega)
        rw [if_neg r] at q
        simp [q]
    · simp
  have idt : B + X * D = 1 := by
    have eq : B + X * (B * D) = D := by
      calc
        _ = B * ((A - X) * D) + X * (B * D) := by rw [d, mul_one]
        _ = A * B * D := by ring
        _ = D := by rw [b, one_mul]
    ext (_ | n)
    · simpa using b0
    rw [map_add, coeff_succ_X_mul, coeff_one]
    have h := zer (n + 1) (by omega)
    by_cases e : Even n
    · rw [if_neg (by simp only [Nat.even_iff] at e ⊢; omega)] at h
      have q := congrArg (coeff (n + 1)) eq
      rwa [map_add, coeff_succ_X_mul, even' n e, h] at q
    · rw [if_pos (by simp only [Nat.even_iff] at e ⊢; omega)] at h
      have q := zer n (by simp only [Nat.even_iff] at e; omega)
      rw [if_neg e] at q
      simp [q, h]
  calc A ^ 2 = A * (A - X) + A * X := by ring
    _ = A * (A - X) * (B + X * D) + A * X := by rw [idt, mul_one]
    _ = (A - X) * (A * B) + A * X * ((A - X) * D) + A * X := by ring
    _ = A - X + 2 * X * A := by rw [b, d, mul_one, mul_one]; ring

theorem odd_two_pow_cancel : ∀ x a m m' : ℕ, Odd m → Odd m' → 2 ^ x * m = 2 ^ a * m' →
    x = a ∧ m = m' := by
  have main : ∀ x a m m' : ℕ, x ≤ a → Odd m → Odd m' → 2 ^ x * m = 2 ^ a * m' →
      x = a ∧ m = m' := by
    intro x a m m' hxa hm hm' h
    have hx : a = x + (a - x) := by omega
    rw [hx, pow_add, mul_assoc] at h
    have hcancel : m = 2 ^ (a - x) * m' :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) x) h
    rcases Nat.eq_zero_or_pos (a - x) with hz | hp
    · rw [hz, pow_zero, one_mul] at hcancel
      exact ⟨by omega, hcancel⟩
    · exfalso
      have hd : 2 ∣ m := by
        rw [hcancel]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) m'
      rw [Nat.odd_iff] at hm; omega
  intro x a m m' hm hm' h
  rcases le_total x a with hxa | hax
  · exact main x a m m' hxa hm hm' h
  · obtain ⟨h1, h2⟩ := main a x m' m hax hm' hm h.symm
    exact ⟨h1.symm, h2.symm⟩

theorem split_pow : ∀ x y : ℕ, x ≤ y → 2 ^ x + 2 ^ y = 2 ^ x * (1 + 2 ^ (y - x)) := by
  intro x y h
  rw [Nat.mul_add, mul_one, ← pow_add]
  congr 2
  omega

theorem odd_one_add : ∀ k : ℕ, 0 < k → Odd (1 + 2 ^ k) := by
  intro k hk
  have : (2 : ℕ) ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  rw [Nat.odd_iff]; omega

/-- A natural number has at most one representation as an unordered sum of two powers of two. -/
theorem tpa : ∀ x y a b : ℕ, 2 ^ x + 2 ^ y = 2 ^ a + 2 ^ b →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have core : ∀ x y a b : ℕ, x ≤ y → a ≤ b → 2 ^ x + 2 ^ y = 2 ^ a + 2 ^ b → x = a ∧ y = b := by
    intro x y a b hxy hab h
    rcases eq_or_lt_of_le hxy with e1 | e1 <;> rcases eq_or_lt_of_le hab with e2 | e2
    · subst e1; subst e2
      have : (2 : ℕ) ^ x = 2 ^ a := by omega
      have := Nat.pow_right_injective (le_refl 2) this
      exact ⟨this, this⟩
    · exfalso
      subst e1
      rw [show (2:ℕ) ^ x + 2 ^ x = 2 ^ (x + 1) * 1 by rw [pow_succ]; ring,
        split_pow a b (le_of_lt e2)] at h
      have := (odd_two_pow_cancel _ _ _ _ (by decide) (odd_one_add (b - a) (by omega)) h).2
      have : 0 < 2 ^ (b - a) := pow_pos (by norm_num) _
      omega
    · exfalso
      subst e2
      rw [show (2:ℕ) ^ a + 2 ^ a = 2 ^ (a + 1) * 1 by rw [pow_succ]; ring,
        split_pow x y (le_of_lt e1)] at h
      have := (odd_two_pow_cancel _ _ _ _ (odd_one_add (y - x) (by omega)) (by decide) h).2
      have : 0 < 2 ^ (y - x) := pow_pos (by norm_num) _
      omega
    · rw [split_pow x y (le_of_lt e1), split_pow a b (le_of_lt e2)] at h
      obtain ⟨h1, h2⟩ := odd_two_pow_cancel _ _ _ _ (odd_one_add (y - x) (by omega))
        (odd_one_add (b - a) (by omega)) h
      have h3 : (2:ℕ) ^ (y - x) = 2 ^ (b - a) := by omega
      have h4 := Nat.pow_right_injective (le_refl 2) h3
      exact ⟨h1, by omega⟩
  intro x y a b h
  rcases le_total x y with hxy | hyx <;> rcases le_total a b with hab | hba
  · exact Or.inl (core x y a b hxy hab h)
  · have := core x y b a hxy hba (by omega)
    exact Or.inr ⟨this.1, this.2⟩
  · have := core y x a b hyx hab (by omega)
    exact Or.inr ⟨this.2, this.1⟩
  · have := core y x b a hyx hba (by omega)
    exact Or.inl ⟨this.2, this.1⟩

theorem not_both (k i j : ℕ) (hij : i ≠ j) : (2:ℕ) ^ (k + 1) ≠ 2 ^ i + 2 ^ j := by
  intro h
  rw [show (2:ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k by rw [pow_succ]; ring] at h
  rcases tpa k k i j h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hij (by omega)

theorem pow_ne_add (K i j : ℕ) (hij : i ≠ j) : (2:ℕ) ^ K ≠ 2 ^ i + 2 ^ j := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have h1 : (1:ℕ) ≤ 2 ^ i := Nat.one_le_two_pow
    have h2 : (1:ℕ) ≤ 2 ^ j := Nat.one_le_two_pow
    simp only [pow_zero]; omega
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    exact not_both k i j hij

theorem succ_pow (k K : ℕ) (h : (2:ℕ) ^ k + 1 = 2 ^ K) : k = 0 ∧ K = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨rfl, ?_⟩
    have h2 : (2:ℕ) ^ 1 = 2 ^ K := by simpa using h
    have := Nat.pow_right_injective (le_refl 2) h2
    omega
  · exfalso
    have he : 2 ∣ (2:ℕ) ^ k := dvd_pow_self 2 (by omega)
    have hK : 0 < K := by
      rcases Nat.eq_zero_or_pos K with rfl | h'
      · rw [pow_zero] at h
        have : (1:ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      · exact h'
    have he2 : 2 ∣ (2:ℕ) ^ K := dvd_pow_self 2 (by omega)
    omega

theorem two_le_pow (k : ℕ) : (2:ℕ) ≤ 2 ^ (k + 1) := by
  rw [pow_succ]; have : (1:ℕ) ≤ 2 ^ k := Nat.one_le_two_pow; omega

theorem four_le_pow (k : ℕ) : (4:ℕ) ≤ 2 ^ (k + 2) := by
  rw [pow_succ, pow_succ]; have : (1:ℕ) ≤ 2 ^ k := Nat.one_le_two_pow; omega

/-- The degrees carrying an odd coefficient. -/
noncomputable def P : T := PowerSeries.mk fun n => if ∃ k, n = 2 ^ k then 1 else 0

/-- The degrees carrying the correction of order two. -/
noncomputable def V : T := PowerSeries.mk fun n =>
  if (∃ k, n = 2 ^ (k + 2)) ∨ (∃ i j, i ≠ j ∧ n = 2 * (2 ^ i + 2 ^ j)) then 1 else 0

theorem coeff_P (n : ℕ) : coeff n P = if ∃ k, n = 2 ^ k then 1 else 0 := by
  simp only [P, coeff_mk]

theorem coeff_V (n : ℕ) : coeff n V =
    if (∃ k, n = 2 ^ (k + 2)) ∨ (∃ i j, i ≠ j ∧ n = 2 * (2 ^ i + 2 ^ j)) then 1 else 0 := by
  simp only [V, coeff_mk]

/-- Stage three: counting the ordered pairs of powers of two with a given sum. -/
theorem coeff_PP (n : ℕ) : coeff n (P * P) =
    (if ∃ k, n = 2 ^ (k + 1) then 1 else 0) +
      2 * (if ∃ i j, i ≠ j ∧ n = 2 ^ i + 2 ^ j then 1 else 0) := by
  rw [coeff_mul]
  have hsum : ∀ p : ℕ × ℕ, (coeff p.1 P) * (coeff p.2 P)
      = if (∃ k, p.1 = 2 ^ k) ∧ (∃ k, p.2 = 2 ^ k) then (1 : ZMod 4) else 0 := by
    intro p
    rw [coeff_P, coeff_P]
    split_ifs with h1 h2 h3 <;> simp_all
  rw [Finset.sum_congr rfl (fun p _ => hsum p), Finset.sum_boole]
  by_cases hA : ∃ k, n = 2 ^ (k + 1)
  · obtain ⟨K, rfl⟩ := hA
    rw [if_pos ⟨K, rfl⟩, if_neg (by rintro ⟨i, j, hij, h⟩; exact not_both K i j hij h)]
    have : (Finset.HasAntidiagonal.antidiagonal (2 ^ (K + 1))).filter
        (fun p : ℕ × ℕ => (∃ k, p.1 = 2 ^ k) ∧ (∃ k, p.2 = 2 ^ k)) = {(2 ^ K, 2 ^ K)} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      constructor
      · simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by rw [pow_succ]; ring, ⟨K, rfl⟩, ⟨K, rfl⟩⟩
      · rintro ⟨u, v⟩ hm
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hm
        obtain ⟨hs, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hm
        rw [show (2:ℕ) ^ (K + 1) = 2 ^ K + 2 ^ K by rw [pow_succ]; ring] at hs
        rcases tpa a b K K hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> rfl
    rw [this]
    simp
  · by_cases hB : ∃ i j, i ≠ j ∧ n = 2 ^ i + 2 ^ j
    · obtain ⟨I, J, hIJ, rfl⟩ := hB
      rw [if_neg hA, if_pos ⟨I, J, hIJ, rfl⟩]
      have hne : ((2:ℕ) ^ I, (2:ℕ) ^ J) ≠ ((2:ℕ) ^ J, (2:ℕ) ^ I) := by
        intro h
        exact hIJ (Nat.pow_right_injective (le_refl 2) (congrArg Prod.fst h))
      have : (Finset.HasAntidiagonal.antidiagonal ((2:ℕ) ^ I + 2 ^ J)).filter
          (fun p : ℕ × ℕ => (∃ k, p.1 = 2 ^ k) ∧ (∃ k, p.2 = 2 ^ k))
          = {(2 ^ I, 2 ^ J), (2 ^ J, 2 ^ I)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hs, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
          rcases tpa a b I J hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
          · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> subst h1 <;> subst h2
          · exact ⟨rfl, ⟨I, rfl⟩, ⟨J, rfl⟩⟩
          · exact ⟨by ring, ⟨J, rfl⟩, ⟨I, rfl⟩⟩
      rw [this]
      rw [show ({(2 ^ I, 2 ^ J), (2 ^ J, 2 ^ I)} : Finset (ℕ × ℕ)).card = 2 from
        Finset.card_eq_two.mpr ⟨_, _, hne, rfl⟩]
      norm_num
    · rw [if_neg hA, if_neg hB]
      have : (Finset.HasAntidiagonal.antidiagonal n).filter
          (fun p : ℕ × ℕ => (∃ k, p.1 = 2 ^ k) ∧ (∃ k, p.2 = 2 ^ k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨u, v⟩ hm ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hm
        by_cases hab : a = b
        · subst hab
          exact hA ⟨a, by rw [← hm, pow_succ]; ring⟩
        · exact hB ⟨a, b, hab, hm.symm⟩
      rw [this]
      simp

/-- The coefficient identity behind the explicit solution. -/
theorem Pid : P * P + P = 2 * V + X + 2 * (X * P) := by
  ext n
  have hmul2 : ∀ w : T, coeff n (2 * w) = 2 * coeff n w := by
    intro w
    rw [show (2 : T) = C (2 : ZMod 4) from (map_ofNat C 2).symm, coeff_C_mul]
  rw [map_add, map_add, map_add, coeff_PP, coeff_P, coeff_X, hmul2, hmul2, coeff_V]
  rcases n with _ | m
  · have h1 : ¬ ∃ k, (0:ℕ) = 2 ^ (k + 1) := by
      rintro ⟨k, hk⟩; have := two_le_pow k; omega
    have h2 : ¬ ∃ i j : ℕ, i ≠ j ∧ (0:ℕ) = 2 ^ i + 2 ^ j := by
      rintro ⟨i, j, _, hk⟩
      have h3 : (1:ℕ) ≤ 2 ^ i := Nat.one_le_two_pow
      have h4 : (1:ℕ) ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    have h3 : ¬ ∃ k, (0:ℕ) = 2 ^ k := by
      rintro ⟨k, hk⟩; have : (1:ℕ) ≤ 2 ^ k := Nat.one_le_two_pow; omega
    have h4 : ¬ ((∃ k, (0:ℕ) = 2 ^ (k + 2)) ∨
        (∃ i j : ℕ, i ≠ j ∧ (0:ℕ) = 2 * (2 ^ i + 2 ^ j))) := by
      rintro (⟨k, hk⟩ | ⟨i, j, _, hk⟩)
      · have := four_le_pow k; omega
      · have h5 : (1:ℕ) ≤ 2 ^ i := Nat.one_le_two_pow
        have h6 : (1:ℕ) ≤ 2 ^ j := Nat.one_le_two_pow
        omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    simp
  · rw [coeff_succ_X_mul, coeff_P]
    by_cases hA : ∃ k, (m + 1 : ℕ) = 2 ^ k
    · obtain ⟨K, hK⟩ := hA
      have hd : ¬ ∃ i j : ℕ, i ≠ j ∧ (m + 1 : ℕ) = 2 ^ i + 2 ^ j := by
        rintro ⟨i, j, hij, h⟩; exact pow_ne_add K i j hij (by omega)
      have hw2 : ¬ ∃ i j : ℕ, i ≠ j ∧ (m + 1 : ℕ) = 2 * (2 ^ i + 2 ^ j) := by
        rintro ⟨i, j, hij, h⟩
        refine hd ⟨i + 1, j + 1, by omega, ?_⟩
        rw [h, pow_succ, pow_succ]; ring
      rw [if_neg hd]
      rcases K with _ | K1
      · have hm : m = 0 := by simpa using hK
        subst hm
        have e1 : ¬ ∃ k, (0 + 1 : ℕ) = 2 ^ (k + 1) := by
          rintro ⟨k, hk⟩; have := two_le_pow k; omega
        have e2 : ∃ k, (0 + 1 : ℕ) = 2 ^ k := ⟨0, by norm_num⟩
        have e3 : ¬ ((∃ k, (0 + 1 : ℕ) = 2 ^ (k + 2)) ∨
            (∃ i j : ℕ, i ≠ j ∧ (0 + 1 : ℕ) = 2 * (2 ^ i + 2 ^ j))) := by
          rintro (⟨k, hk⟩ | h)
          · have := four_le_pow k; omega
          · exact hw2 h
        have e4 : (0 + 1 : ℕ) = 1 := rfl
        have e5 : ¬ ∃ k, (0:ℕ) = 2 ^ k := by
          rintro ⟨k, hk⟩; have : (1:ℕ) ≤ 2 ^ k := Nat.one_le_two_pow; omega
        rw [if_neg e1, if_pos e2, if_neg e3, if_pos e4, if_neg e5]
        decide
      · rcases K1 with _ | L
        · have hm : m = 1 := by norm_num at hK; omega
          subst hm
          have e1 : ∃ k, (1 + 1 : ℕ) = 2 ^ (k + 1) := ⟨0, by norm_num⟩
          have e2 : ∃ k, (1 + 1 : ℕ) = 2 ^ k := ⟨1, by norm_num⟩
          have e3 : ¬ ((∃ k, (1 + 1 : ℕ) = 2 ^ (k + 2)) ∨
              (∃ i j : ℕ, i ≠ j ∧ (1 + 1 : ℕ) = 2 * (2 ^ i + 2 ^ j))) := by
            rintro (⟨k, hk⟩ | h)
            · have := four_le_pow k; omega
            · exact hw2 h
          have e4 : ¬ ((1 + 1 : ℕ) = 1) := by omega
          have e5 : ∃ k, (1:ℕ) = 2 ^ k := ⟨0, by norm_num⟩
          rw [if_pos e1, if_pos e2, if_neg e3, if_neg e4, if_pos e5]
          decide
        · have hK2 : (m + 1 : ℕ) = 2 ^ (L + 2) := hK
          have hbig : (4:ℕ) ≤ m + 1 := by have := four_le_pow L; omega
          have e1 : ∃ k, (m + 1 : ℕ) = 2 ^ (k + 1) := ⟨L + 1, hK⟩
          have e2 : ∃ k, (m + 1 : ℕ) = 2 ^ k := ⟨L + 2, hK2⟩
          have e3 : ((∃ k, (m + 1 : ℕ) = 2 ^ (k + 2)) ∨
              (∃ i j : ℕ, i ≠ j ∧ (m + 1 : ℕ) = 2 * (2 ^ i + 2 ^ j))) := Or.inl ⟨L, hK2⟩
          have e4 : ¬ ((m + 1 : ℕ) = 1) := by omega
          have e5 : ¬ ∃ k, m = 2 ^ k := by
            rintro ⟨k, hk⟩
            have h6 : (2:ℕ) ^ k + 1 = 2 ^ (L + 2) := by rw [← hK2]; omega
            have := succ_pow k (L + 2) h6
            omega
          rw [if_pos e1, if_pos e2, if_pos e3, if_neg e4, if_neg e5]
          decide
    · have hq : ¬ ∃ k, (m + 1 : ℕ) = 2 ^ (k + 1) := by
        rintro ⟨k, hk⟩; exact hA ⟨k + 1, hk⟩
      have hone : ¬ ((m + 1 : ℕ) = 1) := by
        intro h; exact hA ⟨0, by simpa using h⟩
      have hwA : ¬ ∃ k, (m + 1 : ℕ) = 2 ^ (k + 2) := by
        rintro ⟨k, hk⟩; exact hA ⟨k + 2, hk⟩
      rw [if_neg hq, if_neg hA, if_neg hone]
      by_cases hd : ∃ i j : ℕ, i ≠ j ∧ (m + 1 : ℕ) = 2 ^ i + 2 ^ j
      · obtain ⟨I, J, hIJ, hn⟩ := hd
        rw [if_pos ⟨I, J, hIJ, hn⟩]
        by_cases hpos : 1 ≤ I ∧ 1 ≤ J
        · obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
          obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
          have e3 : ((∃ k, (m + 1 : ℕ) = 2 ^ (k + 2)) ∨
              (∃ i j : ℕ, i ≠ j ∧ (m + 1 : ℕ) = 2 * (2 ^ i + 2 ^ j))) := by
            refine Or.inr ⟨I', J', by omega, ?_⟩
            rw [hn, pow_succ, pow_succ]
            ring
          have e5 : ¬ ∃ k, m = 2 ^ k := by
            rintro ⟨k, hk⟩
            have h2 : (2:ℕ) ^ k + 2 ^ 0 = 2 ^ (I' + 1) + 2 ^ (J' + 1) := by rw [pow_zero]; omega
            rcases tpa k 0 (I' + 1) (J' + 1) h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
          rw [if_pos e3, if_neg e5]
          decide
        · have hzero : I = 0 ∨ J = 0 := by omega
          have e3 : ¬ ((∃ k, (m + 1 : ℕ) = 2 ^ (k + 2)) ∨
              (∃ i j : ℕ, i ≠ j ∧ (m + 1 : ℕ) = 2 * (2 ^ i + 2 ^ j))) := by
            rintro (h | ⟨i, j, hij, h⟩)
            · exact hwA h
            · have h2 : (2:ℕ) ^ (i + 1) + 2 ^ (j + 1) = 2 ^ I + 2 ^ J := by
                rw [pow_succ, pow_succ]; omega
              rcases tpa (i + 1) (j + 1) I J h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
          have e5 : ∃ k, m = 2 ^ k := by
            rcases hzero with h | h
            · subst h; exact ⟨J, by rw [pow_zero] at hn; omega⟩
            · subst h; exact ⟨I, by rw [pow_zero] at hn; omega⟩
          rw [if_neg e3, if_pos e5]
          decide
      · have e3 : ¬ ((∃ k, (m + 1 : ℕ) = 2 ^ (k + 2)) ∨
            (∃ i j : ℕ, i ≠ j ∧ (m + 1 : ℕ) = 2 * (2 ^ i + 2 ^ j))) := by
          rintro (h | ⟨i, j, hij, h⟩)
          · exact hwA h
          · exact hd ⟨i + 1, j + 1, by omega, by rw [h, pow_succ, pow_succ]; ring⟩
        have e5 : ¬ ∃ k, m = 2 ^ k := by
          rintro ⟨k, hk⟩
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · exact hA ⟨1, by norm_num at hk; omega⟩
          · exact hd ⟨k, 0, by omega, by rw [pow_zero]; omega⟩
        rw [if_neg hd, if_neg e3, if_neg e5]
        decide

theorem four0 : (4 : T) = 0 := by
  rw [← map_ofNat (C : ZMod 4 →+* T) 4, show ((4 : ZMod 4)) = 0 from by decide, map_zero]

/-- The explicit solution of the equation mod four. -/
noncomputable def Zs : T := 1 + P + 2 * V

theorem Zs_eq : Zs ^ 2 = Zs - X + 2 * X * Zs := by
  simp only [Zs]
  linear_combination Pid + (V + V ^ 2 + P * V - X * V) * four0

theorem Zs_const : constantCoeff Zs = 1 := by
  have h1 : constantCoeff P = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_P]
    rw [if_neg (by rintro ⟨k, hk⟩; have : (1:ℕ) ≤ 2 ^ k := Nat.one_le_two_pow; omega)]
  have h2 : constantCoeff V = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_V]
    refine if_neg ?_
    rintro (⟨k, hk⟩ | ⟨i, j, _, hk⟩)
    · have : (1:ℕ) ≤ 2 ^ (k + 2) := Nat.one_le_two_pow; omega
    · have h3 : (1:ℕ) ≤ 2 ^ i := Nat.one_le_two_pow
      have h4 : (1:ℕ) ≤ 2 ^ j := Nat.one_le_two_pow
      omega
  simp only [Zs, map_add, map_one, map_mul, h1, h2]
  ring

/-- Stage two: the equation has a single solution with constant term one. -/
theorem unique4 (A B : T) (ca : constantCoeff A = 1) (cb : constantCoeff B = 1)
    (ha : A ^ 2 = A - X + 2 * X * A) (hb : B ^ 2 = B - X + 2 * X * B) : A = B := by
  have h : (A - B) * (A + B - 1 - 2 * X) = 0 := by linear_combination ha - hb
  have hu : IsUnit (A + B - 1 - 2 * X) := by
    refine isUnit_iff_constantCoeff.mpr ?_
    have hcc : constantCoeff (A + B - 1 - 2 * X) = 1 := by
      simp only [map_add, map_sub, map_mul, map_one, ca, cb, constantCoeff_X]
      ring
    rw [hcc]; exact isUnit_one
  exact sub_eq_zero.mp ((IsUnit.mul_left_eq_zero hu).mp h)

theorem final (A : T) (c : constantCoeff A = 1) (ha : A ^ 2 = A - X + 2 * X * A) (n : ℕ)
    (hn : 1 ≤ n) : coeff n A = 2 ↔ ∃ i j : ℕ, i ≠ j ∧ n = 2 * (2 ^ i + 2 ^ j) := by
  have hAZ : A = Zs := unique4 A Zs c Zs_const ha Zs_eq
  subst hAZ
  have hc : coeff n Zs = (if ∃ k, n = 2 ^ k then 1 else 0)
      + 2 * (if (∃ k, n = 2 ^ (k + 2)) ∨ (∃ i j, i ≠ j ∧ n = 2 * (2 ^ i + 2 ^ j)) then 1 else 0) := by
    simp only [Zs, map_add]
    rw [coeff_P, show (2 : T) = C (2 : ZMod 4) from (map_ofNat C 2).symm, coeff_C_mul, coeff_V,
      coeff_one, if_neg (by omega : ¬ (n = 0))]
    ring
  rw [hc]
  constructor
  · intro h
    by_cases hp : ∃ k, n = 2 ^ k
    · rw [if_pos hp] at h
      by_cases hv : (∃ k, n = 2 ^ (k + 2)) ∨ (∃ i j : ℕ, i ≠ j ∧ n = 2 * (2 ^ i + 2 ^ j))
      · rw [if_pos hv] at h; exact absurd h (by decide)
      · rw [if_neg hv] at h; exact absurd h (by decide)
    · rw [if_neg hp] at h
      by_cases hv : (∃ k, n = 2 ^ (k + 2)) ∨ (∃ i j : ℕ, i ≠ j ∧ n = 2 * (2 ^ i + 2 ^ j))
      · rcases hv with ⟨k, hk⟩ | hv
        · exact absurd ⟨k + 2, hk⟩ hp
        · exact hv
      · rw [if_neg hv] at h; exact absurd h (by decide)
  · rintro ⟨i, j, hij, hnn⟩
    have hp : ¬ ∃ k, n = 2 ^ k := by
      rintro ⟨k, hk⟩
      refine pow_ne_add k (i + 1) (j + 1) (by omega) ?_
      rw [← hk, hnn, pow_succ, pow_succ]; ring
    rw [if_neg hp, if_pos (Or.inr ⟨i, j, hij, hnn⟩)]
    decide

theorem part_two :
    ∀ A : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 1 →
      (∀ n : ℕ, 1 ≤ n →
        PowerSeries.coeff n (Ring.inverse (A - (n : PowerSeries ℤ) * PowerSeries.X)) = 0) →
      ∀ n : ℕ, 1 ≤ n →
        (Int.ModEq 4 (PowerSeries.coeff n A) 2 ↔
          ∃ i j : ℕ, i ≠ j ∧ n = 2 * (2 ^ i + 2 ^ j)) := by
  intro F c z n hn
  have c4 : constantCoeff (map (Int.castRingHom (ZMod 4)) F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, c, map_one]
  have z4 : ∀ m : ℕ, 1 ≤ m →
      coeff m (Ring.inverse (map (Int.castRingHom (ZMod 4)) F - (m : T) * X)) = 0 := by
    intro m hm
    have hu : IsUnit (F - (m : PowerSeries ℤ) * X) :=
      isUnit_iff_constantCoeff.mpr (by simp [c])
    have hmap : map (Int.castRingHom (ZMod 4)) (F - (m : PowerSeries ℤ) * X)
        = map (Int.castRingHom (ZMod 4)) F - (m : T) * X := by
      rw [map_sub, map_mul, map_natCast, map_X]
    have hu2 : IsUnit (map (Int.castRingHom (ZMod 4)) F - (m : T) * X) := by
      rw [← hmap]; exact hu.map _
    rw [← hmap, ← map_inverse _ _ hu (by rw [hmap]; exact hu2), coeff_map, z m hm, map_zero]
  have hfin := final _ c4 (key4 _ c4 z4) n hn
  rw [coeff_map, eq_intCast] at hfin
  rw [← hfin, show ((2 : ZMod 4)) = ((2 : ℤ) : ZMod 4) from by norm_num,
    ZMod.intCast_eq_intCast_iff]
  norm_num

end OeisA393170C2Mod4

theorem OMA.solution : type_of% @OMA.S_oeis_a393170_c2.main :=
  ⟨ParentMod2.parent_main, OeisA393170C2Mod4.part_two⟩
