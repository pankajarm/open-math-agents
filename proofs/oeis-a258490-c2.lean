import OMAStatements.S_oeis_a258490_c2
import Mathlib

/-!
Route (the proof of the earlier edition oeis-a258490 by @ivillar, pull request 35895, in the shortened form
of @jeanibarz, pull request 66935, lefttosolve2/open-math-agents; its lemmas are reused here with credit).
Let C = 1/W. The coefficients t(m) of T and c(m) of C satisfy first order recurrences. Multiplying the
defining relation by (1 - 3*T)*C gives 48*(1 - 9*x)*(1 - x)*G as a combination of T and C with polynomial
coefficients, so u(m) = a(m) - 10*a(m-1) + 9*a(m-2) is a combination of t(m), t(m-1), c(m), c(m-1), c(m-2)
for m ≥ 3. The left side of the recurrence is a combination of u(n), ..., u(n-3) with polynomial coefficients,
and it reduces to zero with the recurrences of t and c. Every relation used holds from n = 6 on (u(n-3) needs
n - 3 ≥ 3, the recurrence of c is used down to index n - 4 ≥ 1), which gives the cases n = 6 and n = 7 that
the earlier edition left out.
-/

namespace OMA.P_oeis_a258490_c2

namespace AuxT

open PowerSeries

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

theorem key (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 8 * X)
    (hG : G * (1 + (0) * S) = 0 + (1) * S) :
    (2 - 16 * X) * derivative ℚ G + (8) * G = 0 := by
  have d8 : derivative ℚ (8 : ℚ⟦X⟧) = 0 := dnum 8
  have hS2 : S * S = (1 - 8 * X : ℚ⟦X⟧) := by linear_combination hS
  have hk : (1) * G = (0 : ℚ⟦X⟧) + (1) * S := by
    linear_combination hG
  have hPd : derivative ℚ (1 - 8 * X : ℚ⟦X⟧) = -8 := by
    simp [Derivation.leibniz, d8]
  have hSSd : derivative ℚ (S * S) = 2 * S * derivative ℚ S := by
    simp [Derivation.leibniz]
    ring
  have hdS : 2 * S * derivative ℚ S = -8 := by rw [← hSSd, hS2, hPd]
  have hL : derivative ℚ ((1 : ℚ⟦X⟧) * G) = (0) * G + (1) * derivative ℚ G := by
    simp [Derivation.leibniz]
  have hR : derivative ℚ ((0 : ℚ⟦X⟧) + (1 : ℚ⟦X⟧) * S) =
      0 + (0) * S + (1) * derivative ℚ S := by
    simp [Derivation.leibniz]
  have hk2 : (1 : ℚ⟦X⟧) * G = (0 : ℚ⟦X⟧) + (1 : ℚ⟦X⟧) * S := by linear_combination hk
  have hdk : (0) * G + (1) * derivative ℚ G =
      0 + (0) * S + (1) * derivative ℚ S := by
    rw [← hL, ← hR, hk2]
  linear_combination (1) ^ 2 * S * hdS - 2 * (1) ^ 2 * derivative ℚ S * hS -
      (2 * (0) * (1 - 8 * X) + (1) * (-8)) * hk + 2 * (1) * (1 - 8 * X) * hdk

theorem keyC (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 8 * X)
    (hG : G * (1 + (0) * S) = 0 + (1) * S) :
    derivative ℚ G * C 2 + derivative ℚ G * X * C (-16) +
      G * C 8 =
      0 := by
  have h := key S G hS hG
  simp only [map_ofNat, map_neg]
  linear_combination h

theorem rel (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 8 * X)
    (hG : G * (1 + (0) * S) = 0 + (1) * S) (m : ℕ) :
    2 * ((m : ℚ) + 2) * coeff (m + 1 + 1) G + (-16) * ((m : ℚ) + 1) * coeff (m + 1) G +
      8 * coeff (m + 1) G = 0 := by
  have h := congrArg (coeff (m + 1)) (keyC S G hS hG)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative,
    map_zero] at h
  push_cast at h
  linear_combination h

theorem relE0 (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 8 * X)
    (hG : G * (1 + (0) * S) = 0 + (1) * S) :
    2 * coeff (0 + 1) G + 8 * coeff (0) G = 0 := by
  have h := congrArg (coeff (0)) (keyC S G hS hG)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative,
    map_zero, PowerSeries.coeff_zero_mul_X] at h
  push_cast at h
  linear_combination h


theorem hrecT : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 8 * X →
    coeff 0 S = 1 →
    G = S →
    ∀ n : ℕ, 1 ≤ n →
      ((n : ℚ)) * coeff n G + (12 - 8 * (n : ℚ)) * coeff (n - 1) G = 0 := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : m + 1 - 1 = m := rfl
  rw [e1]
  cases m with
  | zero =>
    have r := relE0 (S) G (by linear_combination hS)
        (by linear_combination hG)
    push_cast
    linear_combination ((1 : ℚ) / 2) * r
  | succ m =>
    have r := rel (S) G (by linear_combination hS)
        (by linear_combination hG) m
    push_cast
    linear_combination ((1 : ℚ) / 2) * r

end AuxT

namespace AuxC

open PowerSeries

theorem key (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X)
    (hG : G * (0 + (1) * S) = 1 + (0) * S) :
    (2 - 8 * X) * derivative ℚ G + (-4) * G = 0 := by
  have d4 : derivative ℚ (4 : ℚ⟦X⟧) = 0 := AuxT.dnum 4
  have hS2 : S * S = (1 - 4 * X : ℚ⟦X⟧) := by linear_combination hS
  have hk : (-1 + 4 * X) * G = (0 : ℚ⟦X⟧) + (-1) * S := by
    linear_combination (0 - (1) * S) * hG + (1) * ((1) * G - (0)) * hS
  have hPd : derivative ℚ (1 - 4 * X : ℚ⟦X⟧) = -4 := by
    simp [Derivation.leibniz, d4]
  have hSSd : derivative ℚ (S * S) = 2 * S * derivative ℚ S := by
    simp [Derivation.leibniz]
    ring
  have hdS : 2 * S * derivative ℚ S = -4 := by rw [← hSSd, hS2, hPd]
  have hL : derivative ℚ ((-1 + 4 * X : ℚ⟦X⟧) * G) = (4) * G + (-1 + 4 * X) * derivative ℚ G := by
    simp [Derivation.leibniz, d4]
    ring
  have hR : derivative ℚ ((0 : ℚ⟦X⟧) + (-1 : ℚ⟦X⟧) * S) =
      0 + (0) * S + (-1) * derivative ℚ S := by
    simp [Derivation.leibniz]
  have hk2 : (-1 + 4 * X : ℚ⟦X⟧) * G = (0 : ℚ⟦X⟧) + (-1 : ℚ⟦X⟧) * S := by linear_combination hk
  have hdk : (4) * G + (-1 + 4 * X) * derivative ℚ G =
      0 + (0) * S + (-1) * derivative ℚ S := by
    rw [← hL, ← hR, hk2]
  have hfull : (1 - 4 * X) * ((2 - 8 * X) * derivative ℚ G + (-4) * G - (0)) = 0 := by
    linear_combination (-1) ^ 2 * S * hdS - 2 * (-1) ^ 2 * derivative ℚ S * hS -
      (2 * (0) * (1 - 4 * X) + (-1) * (-4)) * hk + 2 * (-1) * (1 - 4 * X) * hdk
  have hg : (1 - 4 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg (coeff 0) h
    simp at h'
  have h2 := (mul_eq_zero.mp hfull).resolve_left hg
  linear_combination h2

theorem keyC (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X)
    (hG : G * (0 + (1) * S) = 1 + (0) * S) :
    derivative ℚ G * C 2 + derivative ℚ G * X * C (-8) +
      G * C (-4) =
      0 := by
  have h := key S G hS hG
  simp only [map_ofNat, map_neg]
  linear_combination h

theorem rel (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X)
    (hG : G * (0 + (1) * S) = 1 + (0) * S) (m : ℕ) :
    2 * ((m : ℚ) + 2) * coeff (m + 1 + 1) G + (-8) * ((m : ℚ) + 1) * coeff (m + 1) G +
      (-4) * coeff (m + 1) G = 0 := by
  have h := congrArg (coeff (m + 1)) (keyC S G hS hG)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative,
    map_zero] at h
  push_cast at h
  linear_combination h

theorem relE0 (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X)
    (hG : G * (0 + (1) * S) = 1 + (0) * S) :
    2 * coeff (0 + 1) G + (-4) * coeff (0) G = 0 := by
  have h := congrArg (coeff (0)) (keyC S G hS hG)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative,
    map_zero, PowerSeries.coeff_zero_mul_X] at h
  push_cast at h
  linear_combination h


theorem hrecC : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X →
    coeff 0 S = 1 →
    G * S = 1 →
    ∀ n : ℕ, 1 ≤ n →
      ((n : ℚ)) * coeff n G + (2 - 4 * (n : ℚ)) * coeff (n - 1) G = 0 := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : m + 1 - 1 = m := rfl
  rw [e1]
  cases m with
  | zero =>
    have r := relE0 (S) G (by linear_combination hS)
        (by linear_combination hG)
    push_cast
    linear_combination ((1 : ℚ) / 2) * r
  | succ m =>
    have r := rel (S) G (by linear_combination hS)
        (by linear_combination hG) m
    push_cast
    linear_combination ((1 : ℚ) / 2) * r

end AuxC

namespace Aux

open PowerSeries

theorem relC (T W Cc G : ℚ⟦X⟧) (hT : T ^ 2 = 1 - 8 * X)
    (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X))
    (hC : Cc * W = 1) :
    G * C 48 + G * X * C (-480) + G * X * X * C 432 =
      T * C 12 + T * X * C (-12) + Cc * C (-24) + Cc * X * C 240 + Cc * X * X * C (-216) +
        (C 12 + C (-132) * X + C (-72) * X * X) := by
  have h : 48 * (1 - 9 * X) * (1 - X) * G =
      -4 * (1 - X) * (1 - 3 * T) - 24 * (1 - 9 * X) * (1 - X) * Cc + 24 * (1 - 9 * X) -
        8 * (1 - 9 * X) * (1 - X) := by
    linear_combination (-(1 - 3 * T) * Cc) * hG +
      (18 - 27 * Cc - 54 * G + 9 * X + 27 * X * Cc + 54 * X * G) * hT +
      (-6 + 12 * T + 18 * T ^ 2 + 6 * G - 54 * G * T ^ 2 + 3 * X - 12 * X * T + 9 * X * T ^ 2 - 6 * X * G +
        54 * X * G * T ^ 2) * hC
  simp only [map_ofNat, map_neg]
  linear_combination h

theorem uform (T W Cc G : ℚ⟦X⟧) (hT : T ^ 2 = 1 - 8 * X)
    (hG : 6 * (1 + 3 * T) * W * (1 - X) * G = 4 * W * (1 - X) - 3 * (1 + 3 * T) * (1 - X) + 3 * (1 + 3 * T) * W - (1 + 3 * T) * W * (1 - X))
    (hC : Cc * W = 1) (k : ℕ) :
    48 * coeff (k + 1 + 1 + 1) G + (-480) * coeff (k + 1 + 1) G + 432 * coeff (k + 1) G =
      12 * coeff (k + 1 + 1 + 1) T + (-12) * coeff (k + 1 + 1) T + (-24) * coeff (k + 1 + 1 + 1) Cc +
        240 * coeff (k + 1 + 1) Cc + (-216) * coeff (k + 1) Cc := by
  have h := congrArg (coeff (k + 1 + 1 + 1)) (relC T W Cc G hT hG hC)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C,
    Nat.add_one_ne_zero, ↓reduceIte] at h
  linear_combination h

end Aux

theorem core_result : type_of% @OMA.S_oeis_a258490_c2.main := by
  intro T W G hT hT0 hW hW0 hG n hn
  have hc : PowerSeries.constantCoeff W ≠ 0 := by
    have h : PowerSeries.constantCoeff W = 1 := by simpa using hW0
    rw [h]
    exact one_ne_zero
  obtain ⟨Cc, hC⟩ : ∃ Cc : PowerSeries ℚ, Cc * W = 1 := ⟨W⁻¹, PowerSeries.inv_mul_cancel W hc⟩
  have hrt := AuxT.hrecT T T hT hT0 rfl
  have hrc := AuxC.hrecC W Cc hW hW0 hC
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  rw [show j + 6 - 1 = j + 5 from rfl, show j + 6 - 2 = j + 4 from rfl, show j + 6 - 3 = j + 3 from rfl,
    show j + 6 - 4 = j + 2 from rfl, show j + 6 - 5 = j + 1 from rfl]
  have u0 := Aux.uform T W Cc G hT hG hC (j + 3)
  have u1 := Aux.uform T W Cc G hT hG hC (j + 2)
  have u2 := Aux.uform T W Cc G hT hG hC (j + 1)
  have u3 := Aux.uform T W Cc G hT hG hC j
  have t0 := hrt (j + 6) (by omega)
  have t1 := hrt (j + 5) (by omega)
  have t2 := hrt (j + 4) (by omega)
  have t3 := hrt (j + 3) (by omega)
  have c0 := hrc (j + 6) (by omega)
  have c1 := hrc (j + 5) (by omega)
  have c2 := hrc (j + 4) (by omega)
  have c3 := hrc (j + 3) (by omega)
  have c4 := hrc (j + 2) (by omega)
  simp only [show j + 6 - 1 = j + 5 from rfl, show j + 5 - 1 = j + 4 from rfl,
    show j + 4 - 1 = j + 3 from rfl, show j + 3 - 1 = j + 2 from rfl,
    show j + 2 - 1 = j + 1 from rfl] at t0 t1 t2 t3 c0 c1 c2 c3 c4
  simp only [Nat.add_assoc, Nat.reduceAdd] at u0 u1 u2 u3
  push_cast at t0 t1 t2 t3 c0 c1 c2 c3 c4 ⊢
  linear_combination (644812 * ((j : ℚ) + 6) - 832128 * ((j : ℚ) + 6) ^ 2 + 187316 * ((j : ℚ) + 6) ^ 3) / 48 * u0 +
    (19821114 - 35806753 * ((j : ℚ) + 6) + 18978150 * ((j : ℚ) + 6) ^ 2 - 2992511 * ((j : ℚ) + 6) ^ 3) / 48 * u1 +
    (-306501132 + 343866518 * ((j : ℚ) + 6) - 125484666 * ((j : ℚ) + 6) ^ 2 + 14930740 * ((j : ℚ) + 6) ^ 3) / 48 * u2 +
    (958545504 - 862218632 * ((j : ℚ) + 6) + 251508096 * ((j : ℚ) + 6) ^ 2 - 23831008 * ((j : ℚ) + 6) ^ 3) / 48 * u3 +
    (644812 - 832128 * ((j : ℚ) + 6) + 187316 * ((j : ℚ) + 6) ^ 2) / 4 * t0 + (-12083370 + 9224163 * ((j : ℚ) + 6) - 1681299 * ((j : ℚ) + 6) ^ 2) / 4 * t1 +
    (42327423 - 28097814 * ((j : ℚ) + 6) + 4472859 * ((j : ℚ) + 6) ^ 2) / 4 * t2 + (-26626264 + 18033570 * ((j : ℚ) + 6) - 2978876 * ((j : ℚ) + 6) ^ 2) / 4 * t3 +
    (-(644812 - 832128 * ((j : ℚ) + 6) + 187316 * ((j : ℚ) + 6) ^ 2)) / 2 * c0 + (-(-18531490 + 19479879 * ((j : ℚ) + 6) - 4116407 * ((j : ℚ) + 6) ^ 2)) / 2 * c1 +
    (-(196761666 - 159985228 * ((j : ℚ) + 6) + 30076066 * ((j : ℚ) + 6) ^ 2)) / 2 * c2 + (-(-744776730 + 497156305 * ((j : ℚ) + 6) - 79766743 * ((j : ℚ) + 6) ^ 2)) / 2 * c3 +
    (-(479272752 - 324604260 * ((j : ℚ) + 6) + 53619768 * ((j : ℚ) + 6) ^ 2)) / 2 * c4

end OMA.P_oeis_a258490_c2

open OMA.P_oeis_a258490_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a258490_c2.main := core_result
