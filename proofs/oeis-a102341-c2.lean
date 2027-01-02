import OMAStatements.S_oeis_a102341_c2
import Mathlib

/-!
# A102341, corrected edition: infinitude and Stephan's area formula

The block in namespace `OMA.S_oeis_a102341_c2` below, up to and including `orbit_mem`, together
with the body of `A102341Parent.not_finite`, is the merged proof of the former edition (upstream
main, proofs/oeis-a102341.lean), copied unchanged except that its own `import Mathlib` line is
removed, the statement namespace `OMA.S_oeis_a102341` is renamed to `OMA.S_oeis_a102341_c2`, and
its final theorem, which upstream is the top-level `OMA.disproof`, is kept as the lemma
`not_finite` so that it can be used as a conjunct here. That file carries no credit, licence or
attribution line of its own; the author of the accepted solution for this id is the handle
@rexmhall09, and the header of the former edition's statement file credits @Dugongue. It proves
conjunct (i).

`A102341Extra` below is this edition's own work and proves conjunct (ii), Stephan's formula for
the areas. It uses nothing from the copied block except the statement file's definition: the
copied block gives one family of triangles and no classification, no second family, no ordering
of the areas and no A-number, while (ii) needs the complete two-family classification, the
library's Pell theory for c^2 - 3*d^2 = 1, the increasing enumeration of the areas and the
doubling identity for the Pell y-sequence.
-/


/-!
# A102341: close-to-equilateral Heronian triangles — the finiteness statement is false

The triangles `(b + 1, b + 1, b + 2)` have `16 · Area² = (3b + 4) · b · (b + 2)²`, so they are
Heronian with area `(b + 2) w` as soon as `16 w² = (3b + 4) b`.  This Pell-type equation has
the solution `(b, w) = (4, 2)` (the triangle `5, 5, 6` of area `12`) and is preserved by

  `(b, w) ↦ (7b + 16w + 4, 3b + 7w + 2)`,

which strictly increases `b`.  So there are infinitely many such triangles
(`5,5,6`, `65,65,66`, `901,901,902`, …), contradicting finiteness.
-/

namespace OMA.S_oeis_a102341_c2

/-- The Pell-type orbit `(b, w)` starting at `(4, 2)`. -/
def orbit : ℕ → ℕ × ℕ
  | 0 => (4, 2)
  | n + 1 => (7 * (orbit n).1 + 16 * (orbit n).2 + 4, 3 * (orbit n).1 + 7 * (orbit n).2 + 2)

/-- The invariant `16 w² = (3b + 4) b` along the orbit. -/
lemma orbit_inv (n : ℕ) : 16 * (orbit n).2 ^ 2 = (3 * (orbit n).1 + 4) * (orbit n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [orbit]
    nlinarith [ih]

/-- Both coordinates stay positive. -/
lemma orbit_pos (n : ℕ) : 0 < (orbit n).1 ∧ 0 < (orbit n).2 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [orbit]; omega

/-- The first coordinate is strictly increasing. -/
lemma orbit_strictMono : StrictMono fun n => (orbit n).1 :=
  strictMono_nat_of_lt_succ fun n => by simp only [orbit]; omega

/-- Every point of the orbit gives a close-to-equilateral Heronian triangle. -/
lemma orbit_mem (n : ℕ) :
    IsCloseToEquilateralHeronian ((orbit n).1 + 1, (orbit n).1 + 1, (orbit n).1 + 2) := by
  obtain ⟨hb, hw⟩ := orbit_pos n
  have hinv := orbit_inv n
  generalize (orbit n).1 = b at *
  generalize (orbit n).2 = w at *
  refine ⟨by omega, le_rfl, by omega, rfl, (b + 2) * w, Nat.mul_pos (by omega) hw, ?_⟩
  have e1 : b + 1 + (b + 1) + (b + 2) = 3 * b + 4 := by ring
  have e2 : b + 1 + (b + 1) - (b + 2) = b := by omega
  have e3 : b + 1 + (b + 2) - (b + 1) = b + 2 := by omega
  rw [e1, e2, e3]
  linear_combination (b + 2) ^ 2 * hinv

end OMA.S_oeis_a102341_c2

namespace A102341Parent

open OMA.S_oeis_a102341_c2 in
/-- The copied final argument of the merged parent proof: the orbit is an injective family of
close-to-equilateral Heronian triangles, so the set of them is not finite. -/
lemma not_finite :
    ¬ ({t : ℕ × ℕ × ℕ | OMA.S_oeis_a102341_c2.IsCloseToEquilateralHeronian t}.Finite) := by
  intro hfin
  have hinj : Function.Injective
      fun n : ℕ => ((orbit n).1 + 1, (orbit n).1 + 1, (orbit n).1 + 2) :=
    fun m n h => orbit_strictMono.injective (Nat.succ_injective (congrArg Prod.fst h))
  exact Set.infinite_of_injective_forall_mem hinj orbit_mem hfin

end A102341Parent

namespace A102341Extra

open OMA.S_oeis_a102341_c2

private theorem h2 : (1 : ℕ) < 2 := by norm_num

/-- `X j` is the x-part of the j-th solution of the Pell equation c^2 - 3 d^2 = 1. -/
private noncomputable def X (j : ℕ) : ℕ := Pell.xn h2 j
/-- `Y j` is the y-part of the j-th solution of the Pell equation c^2 - 3 d^2 = 1. -/
private noncomputable def Y (j : ℕ) : ℕ := Pell.yn h2 j

private lemma X_sq (j : ℕ) : X j * X j = 3 * (Y j * Y j) + 1 := by
  have h : X j * X j - 3 * Y j * Y j = 1 := Pell.pell_eq h2 j
  rw [mul_assoc] at h
  omega

private lemma X_succ (j : ℕ) : X (j + 1) = 2 * X j + 3 * Y j := by
  have h : X (j + 1) = X j * 2 + 3 * Y j := Pell.xn_succ h2 j
  omega

private lemma Y_succ (j : ℕ) : Y (j + 1) = X j + 2 * Y j := by
  have h : Y (j + 1) = X j + Y j * 2 := Pell.yn_succ h2 j
  omega

private lemma X_zero : X 0 = 1 := rfl
private lemma Y_zero : Y 0 = 0 := rfl
private lemma X_one : X 1 = 2 := Pell.xn_one h2
private lemma Y_one : Y 1 = 1 := Pell.yn_one h2

private lemma X_two : X 2 = 7 := by rw [show (2:ℕ) = 1 + 1 from rfl, X_succ, X_one, Y_one]
private lemma Y_two : Y 2 = 4 := by rw [show (2:ℕ) = 1 + 1 from rfl, Y_succ, X_one, Y_one]

private lemma X_mono : StrictMono X := Pell.strictMono_x h2
private lemma Y_mono : StrictMono Y := Pell.strictMono_y h2

private lemma X_ge (j : ℕ) (hj : 2 ≤ j) : 7 ≤ X j := by
  calc (7:ℕ) = X 2 := X_two.symm
    _ ≤ X j := X_mono.monotone hj

private lemma Y_ge (j : ℕ) (hj : 2 ≤ j) : 4 ≤ Y j := by
  calc (4:ℕ) = Y 2 := Y_two.symm
    _ ≤ Y j := Y_mono.monotone hj

private lemma X_ge_two (j : ℕ) (hj : 1 ≤ j) : 2 ≤ X j := by
  calc (2:ℕ) = X 1 := X_one.symm
    _ ≤ X j := X_mono.monotone hj

/-- Every `X j` is 1 mod 3 for even j and 2 mod 3 for odd j. -/
private lemma X_mod_three (j : ℕ) :
    (j % 2 = 0 ∧ X j % 3 = 1) ∨ (j % 2 = 1 ∧ X j % 3 = 2) := by
  induction j with
  | zero => left; exact ⟨rfl, by rw [X_zero]⟩
  | succ j ih =>
    have hs := X_succ j
    rcases ih with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · right; omega
    · left; omega

/-- The integer `(X j ± 2)/3`: the `k` of the triangle attached to the j-th Pell solution. -/
private noncomputable def kk (j : ℕ) : ℕ := (X j + 2 - 4 * (j % 2)) / 3

private lemma kk_even (j : ℕ) (hj : j % 2 = 0) : 3 * kk j = X j + 2 := by
  have h := X_mod_three j
  unfold kk
  omega

private lemma kk_odd (j : ℕ) (hj : j % 2 = 1) : 3 * kk j + 2 = X j := by
  have h := X_mod_three j
  have h2' : 2 ≤ X j := X_ge_two j (by omega)
  unfold kk
  omega

/-! ### The two families -/

/-- Family I: the triangle (2k+1, 2k+1, 2k+2). -/
private lemma famI_mem (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (he : d * d = 3 * k * k + 2 * k) :
    IsArea ((k + 1) * d) := by
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), 2 * k + 1, 2 * k + 1, 2 * k + 2,
    by omega, le_rfl, by omega, by omega, ?_⟩
  have t1 : 2 * k + 1 + (2 * k + 1) + (2 * k + 2) = 6 * k + 4 := by omega
  have t2 : 2 * k + 1 + (2 * k + 1) - (2 * k + 2) = 2 * k := by omega
  have t3 : 2 * k + 1 + (2 * k + 2) - (2 * k + 1) = 2 * k + 2 := by omega
  rw [t1, t2, t3]
  nlinarith [he]

/-- Family II: the triangle (2k, 2k+1, 2k+1). -/
private lemma famII_mem (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (he : d * d = 3 * k * k + 4 * k + 1) : IsArea (k * d) := by
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), 2 * k, 2 * k + 1, 2 * k + 1,
    by omega, by omega, le_rfl, by omega, ?_⟩
  have t1 : 2 * k + (2 * k + 1) + (2 * k + 1) = 6 * k + 2 := by omega
  have t2 : 2 * k + (2 * k + 1) - (2 * k + 1) = 2 * k := by omega
  have t4 : 2 * k + 1 + (2 * k + 1) - 2 * k = 2 * k + 2 := by omega
  rw [t1, t2, t4]
  nlinarith [he]

/-- Conversely every close-to-equilateral Heronian area lies in one of the two families. -/
private lemma isArea_families (A : ℕ) (h : IsArea A) :
    (∃ k d : ℕ, 1 ≤ k ∧ 1 ≤ d ∧ d * d = 3 * k * k + 2 * k ∧ A = (k + 1) * d) ∨
    (∃ k d : ℕ, 1 ≤ k ∧ 1 ≤ d ∧ d * d = 3 * k * k + 4 * k + 1 ∧ A = k * d) := by
  obtain ⟨hA, a, b, c, ha, hab, hbc, hc, hEq⟩ := h
  subst hc
  have hb : b = a ∨ b = a + 1 := by omega
  rcases hb with rfl | rfl
  · left
    have t1 : b + b + (b + 1) = 3 * b + 1 := by omega
    have t2 : b + b - (b + 1) = b - 1 := by omega
    have t3 : b + (b + 1) - b = b + 1 := by omega
    rw [t1, t2, t3] at hEq
    have hb2 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with hlt | hge
      · have : b = 1 := by omega
        subst this
        simp at hEq
        omega
      · exact hge
    have hodd : b % 2 = 1 := by
      by_contra hcon
      obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
      have h1 : 2 * t - 1 = 2 * (t - 1) + 1 := by omega
      rw [h1] at hEq
      have ho : Odd ((3 * (2 * t) + 1) * (2 * (t - 1) + 1) * (2 * t + 1) * (2 * t + 1)) :=
        Odd.mul (Odd.mul (Odd.mul ⟨3 * t, by ring⟩ ⟨t - 1, by ring⟩) ⟨t, by ring⟩)
          ⟨t, by ring⟩
      rw [← hEq] at ho
      obtain ⟨m, hm⟩ := ho
      omega
    obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    have hk : 1 ≤ k := by omega
    have u1 : 3 * (2 * k + 1) + 1 = 6 * k + 4 := by omega
    have u2 : 2 * k + 1 - 1 = 2 * k := by omega
    have u3 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [u1, u2, u3] at hEq
    have hA2 : 16 * A ^ 2 = 16 * ((k + 1) ^ 2 * (3 * k * k + 2 * k)) := by rw [hEq]; ring
    have hA2' : A ^ 2 = (k + 1) ^ 2 * (3 * k * k + 2 * k) := by omega
    have hdvd : (k + 1) ∣ A :=
      (Nat.pow_dvd_pow_iff (two_ne_zero)).mp ⟨3 * k * k + 2 * k, hA2'⟩
    obtain ⟨d, rfl⟩ := hdvd
    have key : (k + 1) ^ 2 * (d * d) = (k + 1) ^ 2 * (3 * k * k + 2 * k) := by
      rw [← hA2']; ring
    have hd2 := Nat.eq_of_mul_eq_mul_left (by positivity) key
    exact ⟨k, d, hk, by nlinarith [hA], hd2, rfl⟩
  · right
    have t1 : a + (a + 1) + (a + 1) = 3 * a + 2 := by omega
    have t2 : a + (a + 1) - (a + 1) = a := by omega
    have t4 : a + 1 + (a + 1) - a = a + 2 := by omega
    rw [t1, t2, t4] at hEq
    have hodd : a % 2 = 0 := by
      by_contra hcon
      obtain ⟨t, rfl⟩ : ∃ t, a = 2 * t + 1 := ⟨a / 2, by omega⟩
      have ho : Odd ((3 * (2 * t + 1) + 2) * (2 * t + 1) * (2 * t + 1) * (2 * t + 1 + 2)) :=
        Odd.mul (Odd.mul (Odd.mul ⟨3 * t + 2, by ring⟩ ⟨t, by ring⟩) ⟨t, by ring⟩)
          ⟨t + 1, by ring⟩
      rw [← hEq] at ho
      obtain ⟨m, hm⟩ := ho
      omega
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    have hk : 1 ≤ k := by omega
    have u1 : 3 * (2 * k) + 2 = 6 * k + 2 := by omega
    have u4 : 2 * k + 2 = 2 * k + 2 := rfl
    have hA2 : 16 * A ^ 2 = 16 * (k ^ 2 * (3 * k * k + 4 * k + 1)) := by rw [hEq]; ring
    have hA2' : A ^ 2 = k ^ 2 * (3 * k * k + 4 * k + 1) := by omega
    have hdvd : k ∣ A := (Nat.pow_dvd_pow_iff (two_ne_zero)).mp ⟨3 * k * k + 4 * k + 1, hA2'⟩
    obtain ⟨d, rfl⟩ := hdvd
    have key : k ^ 2 * (d * d) = k ^ 2 * (3 * k * k + 4 * k + 1) := by rw [← hA2']; ring
    have hd2 := Nat.eq_of_mul_eq_mul_left (by positivity) key
    exact ⟨k, d, hk, by nlinarith [hA], hd2, rfl⟩

/-! ### The classification -/

private lemma pell_exists (x y : ℕ) (hxy : x * x = 3 * (y * y) + 1) :
    ∃ j, x = X j ∧ y = Y j := by
  refine Pell.eq_pell h2 (x := x) (y := y) ?_
  show x * x - 3 * y * y = 1
  rw [mul_assoc]
  omega

private lemma small_index (j x : ℕ) (hx : x = X j) (hge : 4 ≤ x) : 2 ≤ j := by
  by_contra hcon
  interval_cases j
  · rw [X_zero] at hx; omega
  · rw [X_one] at hx; omega

/-- The areas of close-to-equilateral Heronian triangles are exactly the numbers
`kk j * Y j` for `j ≥ 2`. -/
private lemma isArea_iff (A : ℕ) : IsArea A ↔ ∃ j, 2 ≤ j ∧ A = kk j * Y j := by
  constructor
  · intro h
    rcases isArea_families A h with ⟨k, d, hk, hd, hd2, rfl⟩ | ⟨k, d, hk, hd, hd2, rfl⟩
    · obtain ⟨j, hx, hy⟩ := pell_exists (3 * k + 1) d (by nlinarith [hd2])
      have hj2 : 2 ≤ j := small_index j (3 * k + 1) hx (by omega)
      have hpar : j % 2 = 0 := by
        have := X_mod_three j
        omega
      have hkk : kk j = k + 1 := by
        have := kk_even j hpar
        omega
      exact ⟨j, hj2, by rw [hkk, hy]⟩
    · obtain ⟨j, hx, hy⟩ := pell_exists (3 * k + 2) d (by nlinarith [hd2])
      have hj2 : 2 ≤ j := small_index j (3 * k + 2) hx (by omega)
      have hpar : j % 2 = 1 := by
        have := X_mod_three j
        omega
      have hkk : kk j = k := by
        have := kk_odd j hpar
        omega
      exact ⟨j, hj2, by rw [hkk, hy]⟩
  · rintro ⟨j, hj2, rfl⟩
    have hX := X_ge j hj2
    have hY := Y_ge j hj2
    have hsq := X_sq j
    rcases Nat.even_or_odd j with he | ho
    · have hpar : j % 2 = 0 := Nat.even_iff.mp he
      have hkkj := kk_even j hpar
      obtain ⟨k, hk⟩ : ∃ k, kk j = k + 1 := ⟨kk j - 1, by omega⟩
      have hXj : X j = 3 * k + 1 := by omega
      have h3 : 3 * (Y j * Y j) = 9 * (k * k) + 6 * k := by
        rw [hXj] at hsq; nlinarith [hsq]
      have hd2 : Y j * Y j = 3 * k * k + 2 * k := by
        have : k * k = k * k := rfl
        nlinarith [h3]
      rw [hk]
      exact famI_mem k (Y j) (by omega) (by omega) hd2
    · have hpar : j % 2 = 1 := Nat.odd_iff.mp ho
      have hkkj := kk_odd j hpar
      have hXj : X j = 3 * kk j + 2 := by omega
      have h3 : 3 * (Y j * Y j) = 9 * (kk j * kk j) + 12 * kk j + 3 := by
        rw [hXj] at hsq; nlinarith [hsq]
      have hd2 : Y j * Y j = 3 * kk j * kk j + 4 * kk j + 1 := by nlinarith [h3]
      exact famII_mem (kk j) (Y j) (by omega) (by omega) hd2

/-! ### The enumeration in increasing order -/

private lemma Y_ge_one (j : ℕ) (hj : 1 ≤ j) : 1 ≤ Y j := by
  calc (1:ℕ) = Y 1 := Y_one.symm
    _ ≤ Y j := Y_mono.monotone hj

private lemma kk_lt (j : ℕ) (hj : 1 ≤ j) : kk j < kk (j + 1) := by
  have hs := X_succ j
  have hX := X_ge_two j hj
  have hY := Y_ge_one j hj
  rcases Nat.even_or_odd j with he | ho
  · have hpar : j % 2 = 0 := Nat.even_iff.mp he
    have h1 := kk_even j hpar
    have h3 := kk_odd (j + 1) (by omega)
    omega
  · have hpar : j % 2 = 1 := Nat.odd_iff.mp ho
    have h1 := kk_odd j hpar
    have h3 := kk_even (j + 1) (by omega)
    omega

/-- The areas, listed in increasing order from the entry's first term. -/
private noncomputable def area (m : ℕ) : ℕ := kk (m + 2) * Y (m + 2)

private lemma area_strictMono : StrictMono area := by
  apply strictMono_nat_of_lt_succ
  intro m
  exact Nat.mul_lt_mul'' (kk_lt (m + 2) (by omega)) (Y_mono (by omega))

private lemma area_mem (m : ℕ) : IsArea (area m) := (isArea_iff _).mpr ⟨m + 2, by omega, rfl⟩

private lemma area_surj (A : ℕ) (h : IsArea A) : ∃ m, A = area m := by
  obtain ⟨j, hj, hA⟩ := (isArea_iff A).mp h
  refine ⟨j - 2, ?_⟩
  unfold area
  rw [show j - 2 + 2 = j by omega]
  exact hA

private lemma isArea_infinite : (Set.ofPred IsArea).Infinite :=
  Set.infinite_of_injective_forall_mem area_strictMono.injective area_mem

/-- `area` is the increasing enumeration of the areas, so it is `Nat.nth IsArea`. -/
private lemma nth_eq (m : ℕ) : Nat.nth IsArea m = area m := by
  have hcond : ∀ n : ℕ,
      n ∈ {n : ℕ | ∀ hf : (Set.ofPred IsArea).Finite, n < hf.toFinset.card} := by
    intro n hf
    exact absurd hf isArea_infinite
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn area ?_ ?_ ?_ (hcond m)).symm
  · intro A hA
    obtain ⟨m, rfl⟩ := area_surj A hA
    exact ⟨m, hcond m, rfl⟩
  · intro m _
    exact area_mem m
  · exact area_strictMono.strictMonoOn _

/-! ### Stephan's formula -/

private lemma Y_succ_succ (j : ℕ) : Y (j + 2) + Y j = 4 * Y (j + 1) := by
  have h1 := Y_succ j
  have h2' : Y (j + 2) = X (j + 1) + 2 * Y (j + 1) := Y_succ (j + 1)
  have h3 := X_succ j
  omega

private lemma Y_four (t : ℕ) : Y (t + 4) + Y t = 14 * Y (t + 2) := by
  have h1 : Y (t + 2) + Y t = 4 * Y (t + 1) := Y_succ_succ t
  have h2' : Y (t + 3) + Y (t + 1) = 4 * Y (t + 2) := Y_succ_succ (t + 1)
  have h3 : Y (t + 4) + Y (t + 2) = 4 * Y (t + 3) := Y_succ_succ (t + 2)
  omega

private lemma two_mul_XY (j : ℕ) : 2 * X j * Y j = Y (2 * j) := by
  have h : Y (j + j) = X j * Y j + Y j * X j := Pell.yn_add h2 j j
  rw [show 2 * j = j + j by ring, h]; ring

private lemma A001353_eq (j : ℕ) : (A001353 j : ℤ) = (Y j : ℤ) := by
  have key : ∀ j : ℕ, (A001353 j : ℤ) = (Y j : ℤ) ∧ (A001353 (j + 1) : ℤ) = (Y (j + 1) : ℤ) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [show A001353 0 = 0 from rfl, Y_zero]; norm_num
      · rw [show A001353 1 = 1 from rfl, Y_one]; norm_num
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨ih2, ?_⟩
      have hrec : A001353 (j + 2) = 4 * A001353 (j + 1) - A001353 j := rfl
      have hY : Y (j + 2) + Y j = 4 * Y (j + 1) := Y_succ_succ j
      have hYZ : (Y (j + 2) : ℤ) + (Y j : ℤ) = 4 * (Y (j + 1) : ℤ) := by exact_mod_cast hY
      rw [hrec, ih1, ih2]
      linarith [hYZ]
  exact (key j).1

private lemma A007655_eq (j : ℕ) : 4 * A007655 (j + 1) = (Y (2 * j) : ℤ) := by
  have key : ∀ j : ℕ, 4 * A007655 (j + 1) = (Y (2 * j) : ℤ) ∧
      4 * A007655 (j + 2) = (Y (2 * j + 2) : ℤ) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [show A007655 1 = 0 from rfl, show 2 * 0 = 0 from rfl, Y_zero]; norm_num
      · rw [show A007655 2 = 14 * A007655 1 - A007655 0 from rfl, show A007655 1 = 0 from rfl,
          show A007655 0 = -1 from rfl, show 2 * 0 + 2 = 2 from rfl, Y_two]
        norm_num
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨by rw [show 2 * (j + 1) = 2 * j + 2 by ring]; exact ih2, ?_⟩
      have hrec : A007655 (j + 3) = 14 * A007655 (j + 2) - A007655 (j + 1) := rfl
      have hY : Y (2 * j + 4) + Y (2 * j) = 14 * Y (2 * j + 2) := Y_four (2 * j)
      have hYZ : (Y (2 * j + 4) : ℤ) + (Y (2 * j) : ℤ) = 14 * (Y (2 * j + 2) : ℤ) := by
        exact_mod_cast hY
      rw [show j + 1 + 2 = j + 3 by ring, hrec, show 2 * (j + 1) + 2 = 2 * j + 4 by ring]
      linarith [ih1, ih2, hYZ]
  exact (key j).1

private lemma area_formula (m : ℕ) :
    3 * (area m : ℤ) = 2 * (A007655 (m + 3) - (-1) ^ (m + 1) * A001353 (m + 2)) := by
  have h1 : 4 * A007655 (m + 3) = (Y (2 * (m + 2)) : ℤ) := A007655_eq (m + 2)
  have h2' : (A001353 (m + 2) : ℤ) = (Y (m + 2) : ℤ) := A001353_eq (m + 2)
  have h3 : 2 * X (m + 2) * Y (m + 2) = Y (2 * (m + 2)) := two_mul_XY (m + 2)
  have h3Z : 2 * (X (m + 2) : ℤ) * (Y (m + 2) : ℤ) = (Y (2 * (m + 2)) : ℤ) := by
    exact_mod_cast h3
  have e2 : 2 * A007655 (m + 3) = (X (m + 2) : ℤ) * (Y (m + 2) : ℤ) := by linarith
  rcases Nat.even_or_odd m with he | ho
  · have hm : m % 2 = 0 := Nat.even_iff.mp he
    have hk := kk_even (m + 2) (by omega)
    have hkZ : 3 * (kk (m + 2) : ℤ) = (X (m + 2) : ℤ) + 2 := by exact_mod_cast hk
    have hsign : (-1 : ℤ) ^ (m + 1) = -1 := Odd.neg_one_pow ⟨m / 2, by omega⟩
    unfold area
    push_cast
    rw [hsign, h2']
    nlinarith [hkZ, e2]
  · have hm : m % 2 = 1 := Nat.odd_iff.mp ho
    have hk := kk_odd (m + 2) (by omega)
    have hkZ : 3 * (kk (m + 2) : ℤ) + 2 = (X (m + 2) : ℤ) := by exact_mod_cast hk
    have hsign : (-1 : ℤ) ^ (m + 1) = 1 := Even.neg_one_pow ⟨(m + 1) / 2, by omega⟩
    unfold area
    push_cast
    rw [hsign, h2']
    nlinarith [hkZ, e2]



/-- Stephan's formula at the entry's own index, the entry's offset being 1. -/
private lemma formula_main :
    ∀ n : ℕ, 1 ≤ n →
      3 * (Nat.nth IsArea (n - 1) : ℤ) =
        2 * (A007655 (n + 2) - (-1) ^ n * A001353 (n + 1)) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega, nth_eq m, show m + 1 + 2 = m + 3 by ring,
    show m + 1 + 1 = m + 2 by ring]
  exact area_formula m

end A102341Extra

theorem OMA.solution : type_of% @OMA.S_oeis_a102341_c2.main :=
  ⟨A102341Parent.not_finite, A102341Extra.formula_main⟩
