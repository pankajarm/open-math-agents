import OMAStatements.S_arxiv_2607_17210_c2
import Mathlib

namespace WeylMilnor
open OMA.S_arxiv_2607_17210_c2

/-- The Levi-Civita connection in coordinates: `α(X,Y) = (μX) × Y` with Milnor's numbers `μ`. -/
lemma alpha_eq (a X Y : V) : α a X Y =
    ![(a 0 - a 1 + a 2) / 2 * X 1 * Y 2 - (a 0 + a 1 - a 2) / 2 * X 2 * Y 1,
      (a 0 + a 1 - a 2) / 2 * X 2 * Y 0 - (-a 0 + a 1 + a 2) / 2 * X 0 * Y 2,
      (-a 0 + a 1 + a 2) / 2 * X 0 * Y 1 - (a 0 - a 1 + a 2) / 2 * X 1 * Y 0] := by
  funext k
  fin_cases k <;>
  simp [α, U, br, dotProduct, Fin.sum_univ_three] <;> ring

lemma dot3 (X Y : V) : X ⬝ᵥ Y = X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- The quadratic form of the sectional curvature in the normal vector. -/
noncomputable def Q (a E : V) (x y z : ℝ) : ℝ :=
  let m0 := (-a 0 + a 1 + a 2) / 2
  let m1 := (a 0 - a 1 + a 2) / 2
  let m2 := (a 0 + a 1 - a 2) / 2
  (m0 * m2 + m0 * m1 - m1 * m2) * x ^ 2 + (m0 * m1 + m1 * m2 - m0 * m2) * y ^ 2
    + (m1 * m2 + m0 * m2 - m0 * m1) * z ^ 2
    + E 0 * (a 1 - a 2) * y * z + E 1 * (a 2 - a 0) * z * x + E 2 * (a 0 - a 1) * x * y
    - (E 0 * x + E 1 * y + E 2 * z) ^ 2

/-- The curvature contracted, before the vectors are normalised. -/
lemma sec_raw (a E X Y : V) : sec a E X Y = sec a 0 X Y
    + (Y ⬝ᵥ E) * ((Y ⬝ᵥ E) * (X ⬝ᵥ X) - (X ⬝ᵥ E) * (X ⬝ᵥ Y))
    + ((Y ⬝ᵥ Y) * (X ⬝ᵥ E) - (X ⬝ᵥ Y) * (Y ⬝ᵥ E)) * (X ⬝ᵥ E)
    + (E ⬝ᵥ E) * ((X ⬝ᵥ Y) ^ 2 - (Y ⬝ᵥ Y) * (X ⬝ᵥ X))
    + (Y ⬝ᵥ α a X E) * (X ⬝ᵥ Y) - (Y ⬝ᵥ α a Y E) * (X ⬝ᵥ X)
    + (X ⬝ᵥ Y) * (α a Y E ⬝ᵥ X) - (Y ⬝ᵥ Y) * (α a X E ⬝ᵥ X) := by
  simp only [sec, curv, weyl, alpha_eq, br, dot3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val, Pi.zero_apply]
  ring

lemma formula (a E X Y : V) (h : UnitOrthogonal X Y) :
    sec a E X Y = sec a 0 X Y + (Y ⬝ᵥ E) ^ 2 + (X ⬝ᵥ E) ^ 2 - E ⬝ᵥ E
        - Y ⬝ᵥ α a Y E - α a X E ⬝ᵥ X := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [sec_raw, h1, h2, h3]
  ring

lemma sec_zero (a X Y : V) : sec a 0 X Y =
    Q a 0 (X 1 * Y 2 - X 2 * Y 1) (X 2 * Y 0 - X 0 * Y 2) (X 0 * Y 1 - X 1 * Y 0) := by
  simp only [sec, curv, weyl, alpha_eq, br, dot3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val, Pi.zero_apply, Q]
  ring

/-- Columns of an orthogonal matrix are orthonormal. -/
lemma complete (X Y : V) (h : UnitOrthogonal X Y) (i j : Fin 3) :
    X i * X j + Y i * Y j +
      ![X 1 * Y 2 - X 2 * Y 1, X 2 * Y 0 - X 0 * Y 2, X 0 * Y 1 - X 1 * Y 0] i *
      ![X 1 * Y 2 - X 2 * Y 1, X 2 * Y 0 - X 0 * Y 2, X 0 * Y 1 - X 1 * Y 0] j =
      if i = j then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [dot3] at h1 h2 h3
  let O : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![X, Y, ![X 1 * Y 2 - X 2 * Y 1, X 2 * Y 0 - X 0 * Y 2, X 0 * Y 1 - X 1 * Y 0]]
  have hO : O * O.transpose = 1 := by
    ext k l
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases k <;> fin_cases l <;> simp [O]
    · linear_combination h1
    · linear_combination h3
    · ring
    · linear_combination h3
    · linear_combination h2
    · ring
    · ring
    · ring
    · linear_combination (Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2) * h1 + h2
        - (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) * h3
  have hO1 : O.transpose * O = 1 := mul_eq_one_comm.mp hO
  have hO' := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) hO1
  beta_reduce at hO'
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at hO'
  exact hO'

lemma sec_eq_Q (a E X Y : V) (h : UnitOrthogonal X Y) : sec a E X Y =
    Q a E (X 1 * Y 2 - X 2 * Y 1) (X 2 * Y 0 - X 0 * Y 2) (X 0 * Y 1 - X 1 * Y 0) := by
  have h00 := complete X Y h 0 0
  have h11 := complete X Y h 1 1
  have h22 := complete X Y h 2 2
  have h01 := complete X Y h 0 1
  have h02 := complete X Y h 0 2
  have h12 := complete X Y h 1 2
  rw [formula a E X Y h, sec_zero]
  simp only [Matrix.cons_val, if_true, Fin.isValue, Fin.reduceEq, if_false] at h00 h11 h22 h01 h02 h12
  simp only [alpha_eq, dot3, Q, Matrix.cons_val, Pi.zero_apply]
  generalize X 1 * Y 2 - X 2 * Y 1 = x at *
  generalize X 2 * Y 0 - X 0 * Y 2 = y at *
  generalize X 0 * Y 1 - X 1 * Y 0 = z at *
  linear_combination E 0 ^ 2 * h00 + E 1 ^ 2 * h11 + E 2 ^ 2 * h22
    + (2 * E 0 * E 1 - E 2 * (a 0 - a 1)) * h01 + (2 * E 0 * E 2 - E 1 * (a 2 - a 0)) * h02
    + (2 * E 1 * E 2 - E 0 * (a 1 - a 2)) * h12

lemma exists_pair (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : ∃ X Y : V, UnitOrthogonal X Y ∧
    X 1 * Y 2 - X 2 * Y 1 = x ∧ X 2 * Y 0 - X 0 * Y 2 = y ∧ X 0 * Y 1 - X 1 * Y 0 = z := by
  obtain ⟨u, v, w, h1, h2⟩ : ∃ u v w : ℝ, u ^ 2 + v ^ 2 + w ^ 2 = 1 ∧ u * x + v * y + w * z = 0 := by
    by_cases h0 : x ^ 2 + y ^ 2 = 0
    · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact ⟨1, 0, 0, by norm_num, by rw [hx]; ring⟩
    · have hp : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hs := Real.sq_sqrt hp.le
      have hs0 := (Real.sqrt_pos.mpr hp).ne'
      refine ⟨-y / √(x ^ 2 + y ^ 2), x / √(x ^ 2 + y ^ 2), 0, ?_, ?_⟩
      · rw [div_pow, div_pow, hs]; field_simp; ring
      · ring
  refine ⟨![u, v, w], ![y * w - z * v, z * u - x * w, x * v - y * u], ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [dot3, Matrix.cons_val]; linear_combination h1
  · simp only [dot3, Matrix.cons_val]
    linear_combination (u ^ 2 + v ^ 2 + w ^ 2) * h + h1 - (u * x + v * y + w * z) * h2
  · simp only [dot3, Matrix.cons_val]; ring
  · simp only [Matrix.cons_val]; linear_combination x * h1 - u * h2
  · simp only [Matrix.cons_val]; linear_combination y * h1 - v * h2
  · simp only [Matrix.cons_val]; linear_combination z * h1 - w * h2

lemma pos_pair (a E : V) (x y z : ℝ) (h : 0 < Q a E x y z) :
    ∃ X Y, UnitOrthogonal X Y ∧ 0 < sec a E X Y := by
  have hn : 0 < x ^ 2 + y ^ 2 + z ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h0 => ?_
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx hy hz
    simp [Q] at h
  have hs := Real.sq_sqrt hn.le
  have hs0 := Real.sqrt_pos.mpr hn
  set s := √(x ^ 2 + y ^ 2 + z ^ 2)
  obtain ⟨X, Y, hXY, e1, e2, e3⟩ := exists_pair (x / s) (y / s) (z / s) (by
    rw [div_pow, div_pow, div_pow, hs]; field_simp)
  refine ⟨X, Y, hXY, ?_⟩
  rw [sec_eq_Q a E X Y hXY, e1, e2, e3]
  have : Q a E (x / s) (y / s) (z / s) = Q a E x y z / s ^ 2 := by
    simp only [Q]; field_simp
  rw [this]
  positivity

lemma nonpos_iff (a E : V) : NonPositive a E ↔ ∀ x y z, Q a E x y z ≤ 0 := by
  constructor
  · intro h x y z
    by_contra hc
    obtain ⟨X, Y, hXY, hp⟩ := pos_pair a E x y z (not_le.mp hc)
    exact absurd (h X Y hXY) (not_le.mpr hp)
  · intro h X Y hXY
    rw [sec_eq_Q a E X Y hXY]
    exact h _ _ _

/-- The form `Q` for SOL with `h = (a₁ - a₂)/2`, `t = (a₁ + a₂)/2`. -/
lemma Q_sol (a E : V) (h2 : a 2 = 0) (x y z : ℝ) : Q a E x y z =
    (let h := (a 0 - a 1) / 2; let t := (a 0 + a 1) / 2
     (-h ^ 2 - 2 * h * t) * x ^ 2 + (-h ^ 2 + 2 * h * t) * y ^ 2 + h ^ 2 * z ^ 2
      + 2 * h * E 2 * x * y - (h + t) * E 1 * x * z + (t - h) * E 0 * y * z
      - (E 0 * x + E 1 * y + E 2 * z) ^ 2) := by
  simp only [Q, h2]; ring

/-- The third component of `E` cannot exceed `h`. -/
lemma no_large {h t e0 e1 r : ℝ} (hh : 0 < h) (ht : |t| < h) (hr : h < r)
    (H : ∀ x y z : ℝ, (-h ^ 2 - 2 * h * t) * x ^ 2 + (-h ^ 2 + 2 * h * t) * y ^ 2 + h ^ 2 * z ^ 2
      + 2 * h * r * x * y - (h + t) * e1 * x * z + (t - h) * e0 * y * z
      - (e0 * x + e1 * y + r * z) ^ 2 ≤ 0) : False := by
  have hr0 : 0 < r := hh.trans hr
  obtain ⟨p, hp⟩ : ∃ p, p = e0 + e1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = e0 - e1 := ⟨_, rfl⟩
  have I1 : r * (2 * h * r * (r - h) - t * (p * q)) + h * (r + h) * p ^ 2 ≤ 0 := by
    have := H r r (-p)
    rw [hp] at this ⊢; rw [hq]
    nlinarith [this]
  have I2 : h * (r - h) * (q ^ 2 - p ^ 2) - 2 * h ^ 2 * p ^ 2 + 4 * h * (t * (p * q)) ≤ 0 := by
    have := H (q - p) (q + p) 0
    rw [hp, hq] at this ⊢
    nlinarith [this]
  have J1 : h * p ^ 2 < t * (p * q) := by
    by_contra hc
    have hc := not_lt.mp hc
    have h1 : 0 < r * (2 * h * r * (r - h)) := by
      have := sub_pos.mpr hr
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hc hr0.le, mul_nonneg (mul_nonneg hh.le hh.le) (sq_nonneg p)]
  have J2 : p ^ 2 < q ^ 2 := by
    by_contra hc
    have hc := not_lt.mp hc
    have h1 : |p * q| ≤ p ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (p + q), sq_nonneg (p - q)]
    have h2 : t * (p * q) ≤ |t| * |p * q| := by rw [← abs_mul]; exact le_abs_self _
    have h3 : |t| * |p * q| ≤ h * p ^ 2 := mul_le_mul ht.le h1 (abs_nonneg _) hh.le
    linarith
  have K1 : 0 < h * (r - h) * (q ^ 2 - p ^ 2) :=
    mul_pos (mul_pos hh (sub_pos.mpr hr)) (sub_pos.mpr J2)
  nlinarith [mul_lt_mul_of_pos_left J1 hh, mul_nonneg (mul_nonneg hh.le hh.le) (sq_nonneg p)]

lemma cross_zero {A B : ℝ} (H : ∀ z : ℝ, A + B * z ≤ 0) : B = 0 := by
  by_contra hB
  have := H ((1 - A) / B)
  rw [mul_div_cancel₀ _ hB] at this
  linarith

lemma sol (a E : V) (h0 : 0 < a 0) (h1 : a 1 < 0) (h2 : a 2 = 0) : NonPositive a E ↔
    a 0 + a 1 = 0 ∧ E 0 = 0 ∧ E 1 = 0 ∧ (E 2 = (a 0 - a 1) / 2 ∨ E 2 = -((a 0 - a 1) / 2)) := by
  rw [nonpos_iff]
  simp only [Q_sol a E h2]
  obtain ⟨h, hh⟩ : ∃ h, h = (a 0 - a 1) / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (a 0 + a 1) / 2 := ⟨_, rfl⟩
  have e0 : a 0 + a 1 = 2 * t := by rw [ht]; ring
  rw [← hh, ← ht, e0]
  have hpos : 0 < h := by rw [hh]; linarith
  have htl : |t| < h := by rw [abs_lt]; constructor <;> linarith
  have htl2 : t ^ 2 < h ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hpos])
  generalize E 0 = p
  generalize E 1 = q
  generalize E 2 = r
  constructor
  · intro H
    have hr1 : h ^ 2 ≤ r ^ 2 := by nlinarith [H 0 0 1]
    have hr2 : r ≤ h := by
      by_contra hc
      exact no_large hpos htl (not_le.mp hc) H
    have hr3 : -r ≤ h := by
      by_contra hc
      refine no_large (e0 := -p) (e1 := q) hpos htl (not_le.mp hc) fun x y z => ?_
      have := H (-x) y (-z)
      nlinarith [this]
    have hr : r = h ∨ r = -h := by
      have : (r - h) * (r + h) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    have hrr : r ^ 2 = h ^ 2 := by rcases hr with h | h <;> rw [h] <;> ring
    have c1 : -((h + t) * q) - 2 * p * r = 0 := by
      refine cross_zero (A := -h ^ 2 - 2 * h * t - p ^ 2) fun z => ?_
      have := H 1 0 z
      rw [show (p * 1 + q * 0 + r * z) ^ 2 = p ^ 2 + 2 * p * r * z + r ^ 2 * z ^ 2 by ring, hrr] at this
      nlinarith [this]
    have c2 : (t - h) * p - 2 * q * r = 0 := by
      refine cross_zero (A := -h ^ 2 + 2 * h * t - q ^ 2) fun z => ?_
      have := H 0 1 z
      rw [show (p * 0 + q * 1 + r * z) ^ 2 = q ^ 2 + 2 * q * r * z + r ^ 2 * z ^ 2 by ring, hrr] at this
      nlinarith [this]
    have hp : p = 0 := by
      have : (3 * h ^ 2 + t ^ 2) * p = 0 := by
        linear_combination -2 * r * c1 + (h + t) * c2 - 4 * p * hrr
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have hq : q = 0 := by
      have : (h + t) * q = 0 := by rw [hp] at c1; linarith
      refine (mul_eq_zero.mp this).resolve_left ?_
      have := (abs_lt.mp htl).1
      linarith
    subst hp hq
    refine ⟨?_, rfl, rfl, hr⟩
    have key : ∀ y : ℝ, -h ^ 2 - 2 * h * t + (-4 * h * t) * y ≤ 0 := by
      intro y
      rcases hr with hr | hr
      · have := H (y + 1) y 0
        rw [hr] at this
        nlinarith [this]
      · have := H (y + 1) (-y) 0
        rw [hr] at this
        nlinarith [this]
    have := cross_zero key
    have h4 : h * t = 0 := by linarith
    rw [(mul_eq_zero.mp h4).resolve_left hpos.ne', mul_zero]
  · rintro ⟨ht0, rfl, rfl, hr⟩ x y z
    have ht0 : t = 0 := by linarith
    subst ht0
    rcases hr with hr | hr
    · rw [hr]
      nlinarith [sq_nonneg (h * (x - y))]
    · rw [hr]
      nlinarith [sq_nonneg (h * (x + y))]

lemma nil (a E : V) (h0 : a 0 = 0) (h1 : a 1 = 0) (h2 : a 2 ≠ 0) :
    ∃ X Y, UnitOrthogonal X Y ∧ 0 < sec a E X Y := by
  have hp : 0 < a 2 ^ 2 := by positivity
  by_cases h : E 0 ^ 2 + E 1 ^ 2 = 0
  · refine pos_pair a E 1 0 0 ?_
    have hE : E 0 = 0 := by nlinarith [sq_nonneg (E 0), sq_nonneg (E 1)]
    simp only [Q, h0, h1, hE]
    nlinarith
  · have hn : 0 < E 0 ^ 2 + E 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    refine pos_pair a E (-E 1) (E 0) 0 ?_
    simp only [Q, h0, h1]
    nlinarith [mul_pos hp hn]

end WeylMilnor

open OMA.S_arxiv_2607_17210_c2 WeylMilnor in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210_c2.main := by
  refine ⟨formula, sol, nil, ?_⟩
  rintro a E (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) t₀
  · by_contra hc
    push Not at hc
    have val : ∀ t ≥ t₀, (t * E 2) ^ 2 = ((a 0 - a 1) / 2) ^ 2 := by
      intro t ht
      obtain ⟨-, -, -, h⟩ := (sol a (t • E) h0 h1 h2).mp (hc t ht)
      rw [Pi.smul_apply, smul_eq_mul] at h
      rcases h with h | h <;> rw [h]
      ring
    have v1 := val (|t₀| + 1) (by linarith [le_abs_self t₀])
    have v2 := val (|t₀| + 2) (by linarith [le_abs_self t₀])
    have hpos : 0 < ((a 0 - a 1) / 2) ^ 2 := by
      have : 0 < a 0 - a 1 := by linarith
      positivity
    have hE : E 2 ^ 2 * (2 * |t₀| + 3) = 0 := by linear_combination v2 - v1
    have hE' := (mul_eq_zero.mp hE).resolve_right (by positivity)
    rw [mul_pow, hE', mul_zero] at v1
    exact hpos.ne v1
  · refine ⟨t₀, le_rfl, fun h => ?_⟩
    obtain ⟨X, Y, hXY, hp⟩ := nil a (t₀ • E) h0 h1 h2
    exact absurd (h X Y hXY) (not_le.mpr hp)
