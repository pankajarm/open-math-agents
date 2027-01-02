import OMAStatements.S_oeis_a006605_c2
import Mathlib

/-! Proof of oeis-a006605-c2. Part (i) is the proof on upstream main by @Cameron-Lyons (PR #150335), copied
with renamed lemmas; the first proof was by @ivillar (PR #32597). Part (ii) counts paths from each height by their
first step and matches that recursion with the coefficients of X^h * P^(h+1), where P is G expanded by x to x^2.

 The recurrence is the coefficient of `X ^ n` in a linear differential equation for `G` with polynomial
coefficients, written with the operator `F ↦ (X * F)'`, which multiplies the `i`-th coefficient by `i + 1`.
Differentiating the algebraic equation `P(X, G) = 0` gives the derivatives of `G` times the unit `∂P/∂G` as
polynomials in `X`, `G` and lower derivatives. The first lemma clears that unit from the differential equation;
what is left is a polynomial in `X` and `G` that vanishes modulo `P`, the second lemma. -/

theorem A006605C2.elim {R : Type} [CommRing R] (a b c e u v w z t0 t1 t2 t3 s0 s1 P I D E F : R)
    (h1 : D * P = u) (h2 : E * P = v + w * D + z * D ^ 2)
    (h3 : F * P = t0 + t1 * D + t2 * D ^ 2 + t3 * D ^ 3 + (s0 + s1 * D) * E) (hI : P * I = 1)
    (h4 : a * (t0 * P ^ 4 + t1 * u * P ^ 3 + t2 * u ^ 2 * P ^ 2 + t3 * u ^ 3 * P +
        (s0 * P + s1 * u) * (v * P ^ 2 + w * u * P + z * u ^ 2)) +
      b * (v * P ^ 2 + w * u * P + z * u ^ 2) * P ^ 2 + c * u * P ^ 4 + e * P ^ 5 = 0) :
    a * F + b * E + c * D + e = 0 := by
  have e1 : E * P ^ 3 = v * P ^ 2 + w * u * P + z * u ^ 2 := by
    linear_combination P ^ 2 * h2 + (w * P + z * (D * P + u)) * h1
  have e2 : F * P ^ 5 = t0 * P ^ 4 + t1 * u * P ^ 3 + t2 * u ^ 2 * P ^ 2 + t3 * u ^ 3 * P +
      (s0 * P + s1 * u) * (v * P ^ 2 + w * u * P + z * u ^ 2) := by
    linear_combination P ^ 4 * h3 + (t1 * P ^ 3 + t2 * P ^ 2 * (D * P + u) +
      t3 * P * (D ^ 2 * P ^ 2 + D * P * u + u ^ 2) + s1 * E * P ^ 3) * h1 + (s0 * P + s1 * u) * e1
  linear_combination I ^ 5 * (a * e2 + b * P ^ 2 * e1 + c * P ^ 4 * h1 + h4) -
    (a * F + b * E + c * D + e) * (1 + P * I + P ^ 2 * I ^ 2 + P ^ 3 * I ^ 3 + P ^ 4 * I ^ 4) * hI

theorem A006605C2.ident {R : Type} [CommRing R] (X G : R) (h : G = 1 + X * G ^ 2 + X ^ 2 * G ^ 4) :
    (27 * X ^ 3 - 275 * X ^ 4 + 556 * X ^ 5 + 720 * X ^ 6) * (0 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 4 + 24 * G ^ 3 * (G ^ 2 + 2 * X * G ^ 4) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 3 + (6 + 72 * X * G ^ 2) * (G ^ 2 + 2 * X * G ^ 4) ^ 2 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 2 + 24 * X ^ 2 * G * (G ^ 2 + 2 * X * G ^ 4) ^ 3 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) + ((6 * G + 24 * X * G ^ 3) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) + (6 * X + 36 * X ^ 2 * G ^ 2) * (G ^ 2 + 2 * X * G ^ 4)) * (2 * G ^ 4 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 2 + (4 * G + 16 * X * G ^ 3) * (G ^ 2 + 2 * X * G ^ 4) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) + (2 * X + 12 * X ^ 2 * G ^ 2) * (G ^ 2 + 2 * X * G ^ 4) ^ 2)) + (108 * X ^ 2 - 1175 * X ^ 3 + 2142 * X ^ 4 + 4320 * X ^ 5) * (2 * G ^ 4 * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 2 + (4 * G + 16 * X * G ^ 3) * (G ^ 2 + 2 * X * G ^ 4) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) + (2 * X + 12 * X ^ 2 * G ^ 2) * (G ^ 2 + 2 * X * G ^ 4) ^ 2) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 2 + (60 * X - 828 * X ^ 2 + 888 * X ^ 3 + 4860 * X ^ 4) * (G ^ 2 + 2 * X * G ^ 4) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 4 + ((-60 * X - 120 * X ^ 2 + 540 * X ^ 3) * G) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) ^ 5 = 0 := by
  grobner

open PowerSeries in
theorem A006605C2.part1 : ∀ G : ℚ⟦X⟧, G = 1 + X * G ^ 2 + X ^ 2 * G ^ 4 →
      ∀ n : ℕ, 3 ≤ n →
        (6 * (n : ℚ) + 27 * (n : ℚ) ^ 2 + 27 * (n : ℚ) ^ 3) * coeff n G + (68 - 328 * (n : ℚ) + 475 * (n : ℚ) ^ 2 - 275 * (n : ℚ) ^ 3) * coeff (n - 1) G +
          (-2388 + 4634 * (n : ℚ) - 2862 * (n : ℚ) ^ 2 + 556 * (n : ℚ) ^ 3) * coeff (n - 2) G + (-5400 + 8460 * (n : ℚ) - 4320 * (n : ℚ) ^ 2 + 720 * (n : ℚ) ^ 3) * coeff (n - 3) G = 0 := by
  intro G hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have d : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ => by
    rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]; exact Derivation.map_natCast _ k
  have c0 : constantCoeff G = 1 := by simpa using congrArg constantCoeff hG
  have h1 := congrArg (d⁄dX ℚ) hG
  have h2 := congrArg (d⁄dX ℚ) h1
  have h3 := congrArg (d⁄dX ℚ) h2
  simp [Derivation.leibniz, Derivation.leibniz_pow, d] at h1 h2 h3
  have h1' : d⁄dX ℚ G * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) = (G ^ 2 + 2 * X * G ^ 4) := by linear_combination h1
  have h2' : d⁄dX ℚ (d⁄dX ℚ G) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) = 2 * G ^ 4 + (4 * G + 16 * X * G ^ 3) * d⁄dX ℚ G + (2 * X + 12 * X ^ 2 * G ^ 2) * d⁄dX ℚ G ^ 2 := by
    linear_combination h2
  have h3' : d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)) * (1 - 2 * X * G - 4 * X ^ 2 * G ^ 3) = 0 + 24 * G ^ 3 * d⁄dX ℚ G + (6 + 72 * X * G ^ 2) * d⁄dX ℚ G ^ 2 + 24 * X ^ 2 * G * d⁄dX ℚ G ^ 3 + ((6 * G + 24 * X * G ^ 3) + (6 * X + 36 * X ^ 2 * G ^ 2) * d⁄dX ℚ G) * d⁄dX ℚ (d⁄dX ℚ G) := by
    linear_combination h3
  have key : -6 * G + 33 * (d⁄dX ℚ (X * G)) - 54 * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))) + 27 * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) + 68 * (X * (G)) - 328 * (X * (d⁄dX ℚ (X * G))) + 475 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G)))) - 275 * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) - 60 * (X * (X * (G))) + 578 * (X * (X * (d⁄dX ℚ (X * G)))) - 1194 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * G))))) + 556 * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G)))))) - 180 * (X * (X * (X * (d⁄dX ℚ (X * G))))) + 720 * (X * (X * (X * (d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * G))))))) = 0 := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one, map_add]
    linear_combination A006605C2.elim (27 * X ^ 3 - 275 * X ^ 4 + 556 * X ^ 5 + 720 * X ^ 6) (108 * X ^ 2 - 1175 * X ^ 3 + 2142 * X ^ 4 + 4320 * X ^ 5) (60 * X - 828 * X ^ 2 + 888 * X ^ 3 + 4860 * X ^ 4) ((-60 * X - 120 * X ^ 2 + 540 * X ^ 3) * G) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1' h2' h3'
      (PowerSeries.mul_inv_cancel _ (by simp [c0])) (A006605C2.ident X G hG)
  have := congrArg (coeff (m + 3)) key
  simp [← map_ofNat (C (R := ℚ)), coeff_derivative, -Derivation.leibniz] at this
  push_cast at this ⊢
  linear_combination this

namespace A006605C2

open PowerSeries OMA.S_oeis_a006605_c2

/-- Height after the first `k` steps, relative to the start. -/
def pfx (m : ℕ) (f : Fin m → Fin 3) (k : ℕ) : ℤ := ∑ i : Fin m, if i.val < k then step (f i) else 0

/-- Paths from height `h` staying weakly above the axis and ending on it. -/
def good (h : ℤ) (m : ℕ) (f : Fin m → Fin 3) : Prop :=
  (∀ k : ℕ, 0 ≤ h + pfx m f k) ∧ h + ∑ i, step (f i) = 0

noncomputable def D (m : ℕ) (h : ℤ) : ℕ := Nat.card {f : Fin m → Fin 3 // good h m f}

theorem pfx_cons_zero (m : ℕ) (a : Fin 3) (g : Fin m → Fin 3) :
    pfx (m + 1) (Fin.cons a g : Fin (m + 1) → Fin 3) 0 = 0 := by
  simp [pfx]

theorem pfx_cons_succ (m : ℕ) (a : Fin 3) (g : Fin m → Fin 3) (k : ℕ) :
    pfx (m + 1) (Fin.cons a g : Fin (m + 1) → Fin 3) (k + 1) = step a + pfx m g k := by
  simp [pfx, Fin.sum_univ_succ]

theorem good_cons (h : ℤ) (m : ℕ) (a : Fin 3) (g : Fin m → Fin 3) :
    good h (m + 1) (Fin.cons a g : Fin (m + 1) → Fin 3) ↔ 0 ≤ h ∧ good (h + step a) m g := by
  have tot : ∑ i, step ((Fin.cons a g : Fin (m + 1) → Fin 3) i) = step a + ∑ i, step (g i) := by
    simp [Fin.sum_univ_succ]
  unfold good
  rw [tot]
  constructor
  · rintro ⟨hk, ht⟩
    refine ⟨by simpa [pfx_cons_zero] using hk 0, fun k => ?_, by linarith⟩
    have := hk (k + 1)
    rw [pfx_cons_succ] at this
    linarith
  · rintro ⟨h0, hk, ht⟩
    refine ⟨fun k => ?_, by linarith⟩
    cases k with
    | zero => simpa [pfx_cons_zero] using h0
    | succ k =>
      rw [pfx_cons_succ]
      have := hk k
      linarith

theorem D_zero (h : ℤ) : D 0 h = if h = 0 then 1 else 0 := by
  have hg : ∀ f : Fin 0 → Fin 3, good h 0 f ↔ h = 0 := by
    intro f
    unfold good pfx
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact ⟨fun h2 => h2.2, fun h2 => ⟨fun _ => by omega, h2⟩⟩
  unfold D
  split_ifs with hh
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩, ⟨⟨fun i => i.elim0, (hg _).2 hh⟩⟩⟩
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun x => hh ((hg _).1 x.2)⟩

theorem D_succ (m : ℕ) (h : ℤ) :
    D (m + 1) h = if 0 ≤ h then ∑ a : Fin 3, D m (h + step a) else 0 := by
  have e : {f : Fin (m + 1) → Fin 3 // good h (m + 1) f} ≃
      Σ a : Fin 3, {g : Fin m → Fin 3 // 0 ≤ h ∧ good (h + step a) m g} :=
    (Equiv.subtypeEquiv (Fin.consEquiv fun _ => Fin 3).symm (fun f => by
      conv_lhs => rw [← Fin.cons_self_tail f]
      exact good_cons h m _ _)).trans
      (Equiv.subtypeProdEquivSigmaSubtype (fun a g => 0 ≤ h ∧ good (h + step a) m g))
  unfold D
  rw [Nat.card_congr e, Nat.card_sigma]
  split_ifs with hh
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by simp [hh])
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun x => hh x.2.1⟩

theorem D_neg (m : ℕ) (h : ℤ) (hh : h < 0) : D m h = 0 := by
  cases m with
  | zero => rw [D_zero, if_neg (by omega)]
  | succ m => rw [D_succ, if_neg (by omega)]

theorem D_succ_nat (m k : ℕ) :
    D (m + 1) (k : ℤ) = D m ((k + 1 : ℕ) : ℤ) + D m ((k : ℤ) - 1) + D m ((k + 3 : ℕ) : ℤ) := by
  rw [D_succ, if_pos (by positivity), Fin.sum_univ_three]
  simp only [step]
  norm_num
  push_cast
  ring_nf

theorem count_eq (P : ℚ⟦X⟧) (hP : P = 1 + X ^ 2 * P ^ 2 + X ^ 4 * P ^ 4) :
    ∀ m : ℕ, ∀ k : ℕ, (D m (k : ℤ) : ℚ) = coeff m (X ^ k * P ^ (k + 1)) := by
  have c0 : constantCoeff P = 1 := by
    have := congrArg constantCoeff hP
    simpa using this
  intro m
  induction m with
  | zero =>
    intro k
    rw [D_zero, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow, c0, constantCoeff_X]
    cases k with
    | zero => simp
    | succ k => simp; omega
  | succ m ih =>
    intro k
    rw [D_succ_nat]
    cases k with
    | zero =>
      have hid : X ^ 0 * P ^ (0 + 1) = 1 + X * (X ^ 1 * P ^ (1 + 1) + X ^ 3 * P ^ (3 + 1)) := by
        linear_combination hP
      rw [D_neg m (((0 : ℕ) : ℤ) - 1) (by norm_num), hid, map_add, coeff_succ_X_mul, map_add,
        ← ih 1, ← ih 3]
      simp
    | succ j =>
      have hid : X ^ (j + 1) * P ^ (j + 1 + 1) =
          X * (X ^ (j + 1 + 1) * P ^ (j + 1 + 1 + 1) + X ^ j * P ^ (j + 1) +
            X ^ (j + 1 + 3) * P ^ (j + 1 + 3 + 1)) := by
        linear_combination (X ^ (j + 1) * P ^ (j + 1)) * hP
      rw [hid, coeff_succ_X_mul, map_add, map_add, ← ih (j + 1 + 1), ← ih j, ← ih (j + 1 + 3)]
      have : ((j + 1 : ℕ) : ℤ) - 1 = ((j : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      push_cast
      ring

theorem isPath_iff (m : ℕ) (f : Fin m → Fin 3) : IsPath m f ↔ good 0 m f := by
  unfold IsPath good pfx
  simp only [Finset.sum_filter, zero_add]

end A006605C2

open PowerSeries A006605C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a006605_c2.main := by
  refine ⟨A006605C2.part1, ?_⟩
  intro G hG n
  set P : ℚ⟦X⟧ := expand 2 two_ne_zero G with hPdef
  have hP : P = 1 + X ^ 2 * P ^ 2 + X ^ 4 * P ^ 4 := by
    have := congrArg (expand 2 two_ne_zero) hG
    simp only [map_add, map_mul, map_pow, map_one, expand_X] at this
    rw [hPdef]
    linear_combination this
  have hc : Nat.card {f : Fin (2 * n) → Fin 3 // OMA.S_oeis_a006605_c2.IsPath (2 * n) f} = D (2 * n) 0 :=
    Nat.card_congr (Equiv.subtypeEquivRight fun f => isPath_iff _ f)
  rw [hc]
  have := count_eq P hP (2 * n) 0
  simp only [Nat.cast_zero, pow_zero, one_mul, zero_add, pow_one] at this
  rw [this, hPdef, coeff_expand_mul]
