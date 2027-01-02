import OMAStatements.S_arxiv_2607_08473_c2
import Mathlib

namespace VolThree
open OMA.S_arxiv_2607_08473_c2

lemma ne_real {x : ℂ} (h : 0 < x.im) (r : ℝ) : x ≠ r := by
  rintro rfl; simp at h

lemma nondeg {x y z : ℂ} (h : Positive x y z) : Nondegenerate x y z := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by simpa using ne_real h1 0, by simpa using ne_real h2 0, by simpa using ne_real h3 0,
    by simpa using ne_real h1 1, by simpa using ne_real h2 1, by simpa using ne_real h3 1⟩

lemma roots (s p : ℂ) : ∃ x z : ℂ, x + z = s ∧ x * z = p := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4 * p) (n := 2) (by norm_num)
  exact ⟨(s + d) / 2, (s - d) / 2, by ring, by linear_combination -hd / 4⟩

lemma edges7 {x y z : ℂ} (h : Nondegenerate x y z) (h1 : x * y ^ 2 * z = 1) (h2 : x * z - x + y - z = 0) :
    M007Edges x y z := by
  obtain ⟨x0, y0, z0, x1, y1, z1⟩ := h
  have a := sub_ne_zero.2 x1; have b := sub_ne_zero.2 y1; have c := sub_ne_zero.2 z1
  have a' := sub_ne_zero.2 x1.symm; have b' := sub_ne_zero.2 y1.symm; have c' := sub_ne_zero.2 z1.symm
  have k : (x - 1) * (z - 1) = 1 - y := by linear_combination h2
  refine ⟨h1, ?_, ?_⟩
  · have : (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
      ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z) =
      (1 - y) / (((x - 1) * (z - 1)) * (x * y ^ 2 * z)) := by
      rw [show (1 - x) ^ 2 = (x - 1) ^ 2 by ring, show (1 - z) ^ 2 = (z - 1) ^ 2 by ring,
        show (y - 1) ^ 2 = (1 - y) ^ 2 by ring]
      field_simp
    rw [this, k, h1, mul_one, div_self b']
  · field_simp
    linear_combination k

lemma edge7' {x y z : ℂ} (h : Nondegenerate x y z) (he : M007Edges x y z) : x * z - x + y - z = 0 := by
  obtain ⟨x0, y0, z0, x1, y1, z1⟩ := h
  have b' := sub_ne_zero.2 y1.symm
  have := he.2.2
  field_simp at this
  linear_combination this

lemma lam7 {x y z : ℂ} (h : Nondegenerate x y z) : m007Lambda x y z = -(x * (x - 1) * y) / (z - 1) := by
  obtain ⟨x0, y0, z0, x1, y1, z1⟩ := h
  have b := sub_ne_zero.2 y1; have c := sub_ne_zero.2 z1
  unfold m007Lambda
  field_simp
  ring

lemma mu7 {x y z : ℂ} (h : Nondegenerate x y z) : m007Mu x y z = -(z - 1) / ((x - 1) * y * z) := by
  obtain ⟨x0, y0, z0, x1, y1, z1⟩ := h
  have a := sub_ne_zero.2 x1; have a' := sub_ne_zero.2 x1.symm
  unfold m007Mu
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by simp [*]) (by simp [*])]
  ring

/-- the filling equation of m007 in polynomial form -/
lemma fill7 {x y z : ℂ} (h : Nondegenerate x y z) :
    m007Mu x y z ^ 3 * m007Lambda x y z = 1 ↔ x * (z - 1) ^ 2 = (x - 1) ^ 2 * y ^ 2 * z ^ 3 := by
  rw [lam7 h, mu7 h]
  obtain ⟨x0, y0, z0, x1, y1, z1⟩ := h
  have a := sub_ne_zero.2 x1; have c := sub_ne_zero.2 z1
  have : (-(z - 1) / ((x - 1) * y * z)) ^ 3 * (-(x * (x - 1) * y) / (z - 1)) =
      (x * (z - 1) ^ 2) / ((x - 1) ^ 2 * y ^ 2 * z ^ 3) := by field_simp
  rw [this, div_eq_one_iff_eq (by simp [*])]

lemma part1 (x y z : ℂ) (hp : Positive x y z) (he : M007Edges x y z)
    (hs : m007Mu x y z ^ 3 * m007Lambda x y z = 1) : m007Mu x y z = 1 ∧ m007Lambda x y z = 1 := by
  have hn := nondeg hp
  have h1 := he.1
  have h2 := edge7' hn he
  rw [fill7 hn] at hs
  rw [lam7 hn, mu7 hn]
  obtain ⟨x0, y0, z0, x1, y1, z1⟩ := hn
  have a := sub_ne_zero.2 x1; have b := sub_ne_zero.2 y1; have c := sub_ne_zero.2 z1
  obtain ⟨px, py, pz⟩ := hp
  have hsq : (x - z) * (2 * x * z - x - z) = 0 := by
    linear_combination -x * hs - (x - 1) ^ 2 * z ^ 2 * h1
  rcases mul_eq_zero.1 hsq with h | h
  · obtain rfl : x = z := sub_eq_zero.1 h
    have : (x * y - 1) * (x * y + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h3 | h3
    · exfalso
      have h4 : (x - 1) * (x ^ 2 - x - 1) = 0 := by linear_combination x * h2 - h3
      have h5 := (mul_eq_zero.1 h4).resolve_left a
      have hi := congrArg Complex.im h5; have hr := congrArg Complex.re h5
      simp [pow_two] at hi hr
      have h6 : x.re = 1 / 2 := by
        have : x.im * (2 * x.re - 1) = 0 := by linear_combination hi
        have := (mul_eq_zero.1 this).resolve_left px.ne'; linarith
      rw [h6] at hr; nlinarith
    · constructor
      · rw [div_eq_one_iff_eq (by simp [*])]; linear_combination -(x - 1) * h3
      · rw [div_eq_one_iff_eq c]; linear_combination -(x - 1) * h3
  · exfalso
    have hy : x * z = y := by linear_combination h - h2
    have hs' : x + z = 2 * y := by linear_combination 2 * hy - h
    have h3 : (y - 1) * (y ^ 2 + y + 1) = 0 := by linear_combination h1 - y ^ 2 * hy
    have h4 := (mul_eq_zero.1 h3).resolve_left b
    have h5 : (x - y) ^ 2 = -1 - 2 * y := by linear_combination h4 - hy + x * hs'
    have h6 : z.im = 2 * y.im - x.im := by
      have := congrArg Complex.im hs'; simp at this; linarith
    have hi := congrArg Complex.im h4; have hr := congrArg Complex.re h4
    have gi := congrArg Complex.im h5; have gr := congrArg Complex.re h5
    simp [pow_two] at hi hr gi gr
    have h7 : y.re = -1 / 2 := by
      have : y.im * (2 * y.re + 1) = 0 := by linear_combination hi
      have := (mul_eq_zero.1 this).resolve_left py.ne'; linarith
    rw [h7] at hr gr gi
    have h8 : y.im ^ 2 = 3 / 4 := by nlinarith
    set A := x.re - -1 / 2
    set B := x.im - y.im
    have gr' : A ^ 2 = B ^ 2 := by nlinarith
    have gi' : A * B = -y.im := by nlinarith
    have hB : B ^ 2 < y.im ^ 2 := by
      have e1 : B < y.im := by simp only [B]; linarith
      have e2 : -y.im < B := by simp only [B]; linarith
      nlinarith
    have : (B ^ 2) ^ 2 = 3 / 4 := by
      calc (B ^ 2) ^ 2 = (A * B) ^ 2 := by rw [mul_pow, gr']; ring
        _ = _ := by rw [gi', neg_sq, h8]
    nlinarith [sq_nonneg B]

lemma part2 : ∃ x y z : ℂ, Nondegenerate x y z ∧ M007Edges x y z ∧
      m007Mu x y z ^ 3 * m007Lambda x y z = 1 ∧ ¬ (m007Mu x y z = 1 ∧ m007Lambda x y z = 1) := by
  obtain ⟨y, w, h1, h2⟩ := roots (-1) 1
  have hy : y ^ 2 + y + 1 = 0 := by linear_combination y * h1 - h2
  obtain ⟨x, z, h3, h4⟩ := roots (2 * y) y
  have y0 : y ≠ 0 := by rintro rfl; simp at hy
  have y1 : y ≠ 1 := by rintro rfl; norm_num at hy
  have hn : Nondegenerate x y z := by
    refine ⟨?_, y0, ?_, ?_, y1, ?_⟩
    · rintro rfl; exact y0 (by simpa using h4.symm)
    · rintro rfl; exact y0 (by simpa using h4.symm)
    · rintro rfl; exact y1 (by linear_combination h4 - h3)
    · rintro rfl; exact y1 (by linear_combination h4 - h3)
  have e1 : x * y ^ 2 * z = 1 := by linear_combination y ^ 2 * h4 + (y - 1) * hy
  refine ⟨x, y, z, hn, edges7 hn e1 (by linear_combination h4 - h3), ?_, ?_⟩
  · rw [fill7 hn]
    have hx := hn.1
    apply mul_left_cancel₀ hx
    have k : x * (z - 1) = -((x - 1) * z) := by linear_combination 2 * h4 - h3
    linear_combination (x * (z - 1) - (x - 1) * z) * k - (x - 1) ^ 2 * z ^ 2 * e1
  · rintro ⟨h, -⟩
    rw [mu7 hn] at h
    have a := sub_ne_zero.2 hn.2.2.2.1
    have z0 := hn.2.2.1
    rw [div_eq_one_iff_eq (by simp [*])] at h
    have h5 : (1 - y) * (z - (1 + y)) = 0 := by linear_combination -h - y * h4
    have h6 : z = 1 + y := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 y1.symm))
    have h7 : x = y - 1 := by linear_combination h3 - h6
    have h8 : y = -1 := by
      rw [h6, h7] at h4; linear_combination (-1/2 : ℂ) * h4 + (1/2 : ℂ) * hy
    rw [h8] at hy; norm_num at hy

/-- the filling equation of m010 in polynomial form -/
lemma fill10 {x y z : ℂ} (h : Nondegenerate x y z) :
    (m010Mu x y z)⁻¹ * m010Lambda x y z ^ 2 = 1 ↔
      (z - 1) ^ 3 = x * z ^ 3 * y * (x - 1) ^ 2 * (y - 1) := by
  obtain ⟨x0, y0, z0, x1, y1, z1⟩ := h
  have a := sub_ne_zero.2 x1; have b := sub_ne_zero.2 y1; have c := sub_ne_zero.2 z1
  have : (m010Mu x y z)⁻¹ * m010Lambda x y z ^ 2 =
      (z - 1) ^ 3 / (x * z ^ 3 * y * (x - 1) ^ 2 * (y - 1)) := by
    unfold m010Mu m010Lambda
    field_simp
  rw [this, div_eq_one_iff_eq (by simp [*])]

lemma part3 (x y z : ℂ) (hp : Positive x y z) (he : M010Edges x y z)
    (hs : (m010Mu x y z)⁻¹ * m010Lambda x y z ^ 2 = 1) : m010Mu x y z = 1 ∧ m010Lambda x y z = 1 := by
  have hn := nondeg hp
  rw [fill10 hn] at hs
  obtain ⟨h1, h2⟩ := he
  obtain ⟨x0, y0, z0, x1, y1, z1⟩ := hn
  have a := sub_ne_zero.2 x1; have b := sub_ne_zero.2 y1; have c := sub_ne_zero.2 z1
  obtain ⟨px, py, pz⟩ := hp
  have : (x * y * z - 1) * (x * y * z + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 this with h | h
  · exfalso
    have f1 : (x * z) ^ 2 - 3 * (x * z) + x + z = 0 := by
      linear_combination -(x * z) ^ 2 * h2 + ((x * z * y + 1) * (x - 1) * (z - 1) - (x * z * y + 1 - 2 * x * z)) * h
    have f2 : x * (z - 1) ^ 3 - (x - 1) ^ 2 * (1 - x * z) * z = 0 := by
      linear_combination x * hs + (x - 1) ^ 2 * z * (x * y * z + 1 - x * z) * h
    have f3 : (x - z) ^ 2 * (x + 2 * z - 3) = 0 := by
      linear_combination (2*x^2*z + x^2 - 4*x*z - 4*x + 2*z^2 - 3*z + 6) * f1 + (-2*x*z - x + 6) * f2
    rcases mul_eq_zero.1 f3 with h3 | h3
    · obtain rfl : x = z := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h3)
      have h4 : x * (x - 1) ^ 2 * (x + 2) = 0 := by linear_combination f1
      have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero x0 (pow_ne_zero 2 a))
      have := congrArg Complex.im h5; simp at this; linarith
    · have := congrArg Complex.im h3; simp at this; linarith
  · have f1 : (x * z) ^ 2 + x * z + x + z = 0 := by
      linear_combination -(x * z) ^ 2 * h2 + ((x * z * y - 1) * (x - 1) * (z - 1) - (x * z * y - x * z - 1 - x * z)) * h
    have f2 : x * (z - 1) ^ 3 - (x - 1) ^ 2 * (1 + x * z) * z = 0 := by
      linear_combination x * hs + (x - 1) ^ 2 * z * (x * y * z - 1 - x * z) * h
    have f3 : x * z * (z - 1) * ((x - z) * ((x * z) ^ 2 + 3)) = 0 := by
      linear_combination (x^2*z^2 - x*z^3 + x*z^2 - 2*x*z + z) * f1 + (x*z + z) * f2
    have f4 := (mul_eq_zero.1 f3).resolve_left (mul_ne_zero (mul_ne_zero x0 z0) c)
    rcases mul_eq_zero.1 f4 with h3 | h3
    · obtain rfl : x = z := sub_eq_zero.1 h3
      have g : x * (x + 1) * (x ^ 2 - x + 2) = 0 := by linear_combination f1
      have x' : x + 1 ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have g1 := (mul_eq_zero.1 g).resolve_left (mul_ne_zero x0 x')
      have e : x ^ 2 * (y - 1) = -(x - 1) := by linear_combination h - g1
      have e2 : x ^ 2 * y = -1 := by linear_combination h
      constructor
      · have : m010Mu x y x = (x ^ 2 * y) * (x - 1) ^ 3 / (x ^ 2 * (y - 1)) ^ 3 := by
          unfold m010Mu; field_simp
        rw [this, e, e2, div_eq_one_iff_eq (pow_ne_zero _ (neg_ne_zero.2 a))]; ring
      · have : m010Lambda x y x = (x - 1) ^ 2 / (x ^ 2 * (y - 1)) ^ 2 := by
          unfold m010Lambda; field_simp
        rw [this, e, div_eq_one_iff_eq (pow_ne_zero _ (neg_ne_zero.2 a))]; ring
    · exfalso
      -- y ^ 2 = -1/3, x z = 3 y, x + z = 3 - 3 y
      have q : 3 * y ^ 2 + 1 = 0 := by linear_combination y ^ 2 * h3 - h1
      have q1 : x * z = 3 * y := by linear_combination (x * z) * q - 3 * y * h
      have q2 : x + z = 3 - 3 * y := by linear_combination f1 - h3 - q1
      have := congrArg Complex.im q2; simp at this; linarith

lemma part4 : ∃ x y z : ℂ, Nondegenerate x y z ∧ M010Edges x y z ∧
      (m010Mu x y z)⁻¹ * m010Lambda x y z ^ 2 = 1 ∧ ¬ (m010Mu x y z = 1 ∧ m010Lambda x y z = 1) := by
  obtain ⟨y, hy'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / 3 : ℂ) (n := 2) (by norm_num)
  have hy : 3 * y ^ 2 + 1 = 0 := by rw [hy']; norm_num
  obtain ⟨x, z, h3, h4⟩ := roots (3 - 3 * y) (3 * y)
  have y0 : y ≠ 0 := by rintro rfl; simp at hy
  have y1 : y ≠ 1 := by rintro rfl; norm_num at hy
  have y2 : 3 * y - 1 ≠ 0 := by
    intro h
    have : (4 : ℂ) = 0 := by linear_combination 3 * hy - (3 * y + 1) * h
    norm_num at this
  have hn : Nondegenerate x y z := by
    refine ⟨?_, y0, ?_, ?_, y1, ?_⟩
    · rintro rfl; exact y0 (by linear_combination (-1/3 : ℂ) * h4)
    · rintro rfl; exact y0 (by linear_combination (-1/3 : ℂ) * h4)
    · rintro rfl; exact y2 (by linear_combination (1/2 : ℂ) * (h3 - h4))
    · rintro rfl; exact y2 (by linear_combination (1/2 : ℂ) * (h3 - h4))
  have h : x * y * z + 1 = 0 := by linear_combination y * h4 + hy
  have f1 : (x * z) ^ 2 + x * z + x + z = 0 := by
    linear_combination (x * z + 3 * y + 1) * h4 + h3 + 3 * hy
  refine ⟨x, y, z, hn, ⟨by linear_combination (x * y * z - 1) * h, ?_⟩, ?_, ?_⟩
  · linear_combination y ^ 2 * (h4 - h3) + 2 * y * hy - hy
  · rw [fill10 hn]
    have e1 : x = 3 - 3 * y - z := by linear_combination h3
    have e2 : z ^ 2 = (3 - 3 * y) * z - 3 * y := by linear_combination z * h3 - h4
    have e3 : (x * z) ^ 1 = 3 * y := by linear_combination h4
    have e4 : z ^ 3 = (3 - 3 * y) * z ^ 2 - 3 * y * z := by linear_combination z * e2
    have e5 : x * z ^ 3 * y * (x - 1) ^ 2 * (y - 1) = -z ^ 2 * (y - 1) * (x - 1) ^ 2 := by
      linear_combination z ^ 2 * (x - 1) ^ 2 * (y - 1) * h
    have e6 : z ^ 2 * (x - 1) ^ 2 = (3 * y - z) ^ 2 := by
      linear_combination (z * (x - 1) + 3 * y - z) * h4
    have e7 : -z ^ 2 * (y - 1) * (x - 1) ^ 2 = -(y - 1) * (3 * y - z) ^ 2 := by
      linear_combination -(y - 1) * e6
    rw [e5, e7]
    linear_combination e4 - (1 + 2 * y) * e2 + (3 * y - 1) * hy
  · rintro ⟨-, h'⟩
    have b := sub_ne_zero.2 y1
    have x0 := hn.1; have z0 := hn.2.2.1
    have : m010Lambda x y z = (z - 1) ^ 2 / ((x * z) ^ 2 * (y - 1) ^ 2) := by
      unfold m010Lambda; field_simp
    rw [this, h4, div_eq_one_iff_eq (by simp [*])] at h'
    have e2 : z ^ 2 = (3 - 3 * y) * z - 3 * y := by linear_combination z * h3 - h4
    have h5 : (3 * y - 1) * (z + 3) = 0 := by
      linear_combination -h' + e2 - (3 * (y - 1) ^ 2) * hy + hy
    have h6 : z = -3 := by linear_combination (mul_eq_zero.1 h5).resolve_left y2
    rw [h6] at e2
    have h7 : y = 3 := by linear_combination (-1/6 : ℂ) * e2
    rw [h7] at hy; norm_num at hy

end VolThree

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473_c2.main :=
  ⟨VolThree.part1, VolThree.part2, VolThree.part3, VolThree.part4⟩
