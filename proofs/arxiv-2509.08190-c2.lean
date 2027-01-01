import OMAStatements.S_arxiv_2509_08190_c2
import Mathlib

namespace NT2509
open Real Matrix OMA.S_arxiv_2509_08190_c2

lemma sorted_gap {a b c d s : ℝ} (hs : 0 ≤ s) (hs2 : s ^ 2 = 3 / 10)
    (h1 : a + s < b) (h2 : b + s < c) (h3 : c + s < d)
    (h0 : a + b + c + d = 0) (hq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 3 / 2) : False := by
  have e : (b - a) ^ 2 + (c - b) ^ 2 + (d - c) ^ 2 + (c - a) ^ 2 + (d - b) ^ 2 + (d - a) ^ 2 = 6 := by
    linear_combination 4 * hq - (a + b + c + d) * h0
  have k : ∀ x m : ℝ, 0 ≤ m → m < x → m ^ 2 < x ^ 2 := fun x m hm hx =>
    pow_lt_pow_left₀ hx hm (by norm_num)
  have g1 := k (b - a) s hs (by linarith)
  have g2 := k (c - b) s hs (by linarith)
  have g3 := k (d - c) s hs (by linarith)
  have g4 := k (c - a) (2 * s) (by linarith) (by linarith)
  have g5 := k (d - b) (2 * s) (by linarith) (by linarith)
  have g6 := k (d - a) (3 * s) (by linarith) (by linarith)
  nlinarith

/-- Four numbers with sum `0` and square sum `3/2` contain two at distance at most `√(3/10)`. -/
lemma close_pair (h : Fin 4 → ℝ) (h0 : h 0 + h 1 + h 2 + h 3 = 0)
    (hq : h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2 = 3 / 2) :
    ∃ i j, (h i - h j) ^ 2 ≤ 3 / 10 ∧ i ≠ j := by
  by_contra hcon
  have hcon' : ∀ i j, i ≠ j → 3 / 10 < (h i - h j) ^ 2 := by
    intro i j hij
    by_contra hle
    exact hcon ⟨i, j, not_lt.1 hle, hij⟩
  have hs : 0 ≤ √(3 / 10 : ℝ) := sqrt_nonneg _
  have hs2 : √(3 / 10 : ℝ) ^ 2 = 3 / 10 := sq_sqrt (by norm_num)
  generalize √(3 / 10 : ℝ) = s at hs hs2
  have hm := Tuple.monotone_sort h
  have e1 := Equiv.sum_comp (Tuple.sort h) h
  have e2 := Equiv.sum_comp (Tuple.sort h) (fun i => h i ^ 2)
  simp only [Fin.sum_univ_four] at e1 e2
  have step : ∀ i j : Fin 4, i < j → h (Tuple.sort h i) + s < h (Tuple.sort h j) := by
    intro i j hij
    have a1 := hm hij.le
    have a2 := hcon' _ _ (fun e => hij.ne ((Tuple.sort h).injective e))
    simp only [Function.comp] at a1
    by_contra hlt
    have a3 := not_lt.1 hlt
    have a4 : (h (Tuple.sort h j) - h (Tuple.sort h i)) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a5 : (h (Tuple.sort h i) - h (Tuple.sort h j)) ^ 2 =
      (h (Tuple.sort h j) - h (Tuple.sort h i)) ^ 2 := by ring
    linarith
  exact sorted_gap hs hs2 (step 0 1 (by decide)) (step 1 2 (by decide)) (step 2 3 (by decide))
    (by linarith) (by linarith)

/-- the vertices -/
noncomputable def vt (i : Fin 4) : Fin 3 → ℝ :=
  ![![0, 1, -√(1 / 8)], ![√(3 / 4), -1 / 2, -√(1 / 8)],
    ![-√(3 / 4), -1 / 2, -√(1 / 8)], ![0, 0, 3 * √(1 / 8)]] i

lemma sqrt98 : √(9 / 8 : ℝ) = 3 * √(1 / 8) := by
  rw [show (9 / 8 : ℝ) = 3 ^ 2 * (1 / 8) by norm_num, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

lemma a2 : √(3 / 4 : ℝ) ^ 2 = 3 / 4 := sq_sqrt (by norm_num)
lemma b2 : √(1 / 8 : ℝ) ^ 2 = 1 / 8 := sq_sqrt (by norm_num)

lemma vt_mem (i : Fin 4) : vt i ∈ tetrahedron := by
  apply subset_convexHull
  rw [sqrt98]
  fin_cases i <;> simp [vt]

/-- facet inequalities -/
lemma facet {p : Fin 3 → ℝ} (hp : p ∈ tetrahedron) (i : Fin 4) :
    -(3 / 8) ≤ vt i 0 * p 0 + vt i 1 * p 1 + vt i 2 * p 2 := by
  have hconv : Convex ℝ {p : Fin 3 → ℝ | -(3 / 8) ≤ vt i 0 * p 0 + vt i 1 * p 1 + vt i 2 * p 2} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    have e : (b : ℝ) = 1 - a := by linarith
    subst e
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  refine convexHull_min ?_ hconv hp
  have h1 := a2
  have h2 := b2
  rw [sqrt98]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  simp only [Set.mem_ofPred_eq]
  unfold vt
  generalize √(3 / 4 : ℝ) = a at *
  generalize √(1 / 8 : ℝ) = b at *
  rcases hx with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp <;> nlinarith

lemma simplex_diff {x1 x2 x3 x4 y1 y2 y3 y4 : ℝ} (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3)
    (h4 : 0 ≤ x4) (g1 : 0 ≤ y1) (g2 : 0 ≤ y2) (g3 : 0 ≤ y3) (g4 : 0 ≤ y4)
    (hx : x1 + x2 + x3 + x4 = 1) (hy : y1 + y2 + y3 + y4 = 1) :
    (x1 - y1) ^ 2 + (x2 - y2) ^ 2 + (x3 - y3) ^ 2 + (x4 - y4) ^ 2 ≤ 2 := by
  have a : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3,
      mul_nonneg h2 h4, mul_nonneg h3 h4, congrArg (· ^ 2) hx]
  have b : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg g1 g2, mul_nonneg g1 g3, mul_nonneg g1 g4, mul_nonneg g2 g3,
      mul_nonneg g2 g4, mul_nonneg g3 g4, congrArg (· ^ 2) hy]
  nlinarith [mul_nonneg h1 g1, mul_nonneg h2 g2, mul_nonneg h3 g3, mul_nonneg h4 g4]

lemma diam {p q : Fin 3 → ℝ} (hp : p ∈ tetrahedron) (hq : q ∈ tetrahedron) :
    (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 ≤ 3 := by
  have P := facet hp
  have Q := facet hq
  have P0 := P 0; have P1 := P 1; have P2 := P 2; have P3 := P 3
  have Q0 := Q 0; have Q1 := Q 1; have Q2 := Q 2; have Q3 := Q 3
  have h1 := a2
  have h2 := b2
  simp only [vt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at P0 P1 P2 P3 Q0 Q1 Q2 Q3
  generalize √(3 / 4 : ℝ) = a at *
  generalize √(1 / 8 : ℝ) = b at *
  have := simplex_diff (x1 := 1 / 4 + 2 / 3 * (0 * p 0 + 1 * p 1 + -b * p 2))
    (x2 := 1 / 4 + 2 / 3 * (a * p 0 + -1 / 2 * p 1 + -b * p 2))
    (x3 := 1 / 4 + 2 / 3 * (-a * p 0 + -1 / 2 * p 1 + -b * p 2))
    (x4 := 1 / 4 + 2 / 3 * (0 * p 0 + 0 * p 1 + 3 * b * p 2))
    (y1 := 1 / 4 + 2 / 3 * (0 * q 0 + 1 * q 1 + -b * q 2))
    (y2 := 1 / 4 + 2 / 3 * (a * q 0 + -1 / 2 * q 1 + -b * q 2))
    (y3 := 1 / 4 + 2 / 3 * (-a * q 0 + -1 / 2 * q 1 + -b * q 2))
    (y4 := 1 / 4 + 2 / 3 * (0 * q 0 + 0 * q 1 + 3 * b * q 2))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by ring) (by ring)
  have e : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 = 3 / 2 *
    ((1 / 4 + 2 / 3 * (0 * p 0 + 1 * p 1 + -b * p 2) - (1 / 4 + 2 / 3 * (0 * q 0 + 1 * q 1 + -b * q 2))) ^ 2
    + (1 / 4 + 2 / 3 * (a * p 0 + -1 / 2 * p 1 + -b * p 2) - (1 / 4 + 2 / 3 * (a * q 0 + -1 / 2 * q 1 + -b * q 2))) ^ 2
    + (1 / 4 + 2 / 3 * (-a * p 0 + -1 / 2 * p 1 + -b * p 2) - (1 / 4 + 2 / 3 * (-a * q 0 + -1 / 2 * q 1 + -b * q 2))) ^ 2
    + (1 / 4 + 2 / 3 * (0 * p 0 + 0 * p 1 + 3 * b * p 2) - (1 / 4 + 2 / 3 * (0 * q 0 + 0 * q 1 + 3 * b * q 2))) ^ 2) := by
    linear_combination (-4 / 3 * (p 0 - q 0) ^ 2) * h1 - 8 * (p 2 - q 2) ^ 2 * h2
  rw [e]; linarith

/-- squared length of a plane vector -/
def nq (w : Fin 2 → ℝ) : ℝ := w 0 ^ 2 + w 1 ^ 2

/-- component along the direction of projection -/
noncomputable def nrm (θ φ : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  -cos φ * d 0 + sin θ * sin φ * d 1 + cos θ * sin φ * d 2

lemma proj_sq (θ φ : ℝ) (p q : Fin 3 → ℝ) :
    nq (Mproj θ φ *ᵥ p - Mproj θ φ *ᵥ q) =
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 - (nrm θ φ p - nrm θ φ q) ^ 2 := by
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq φ
  have e1 : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith
  have e2 : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith
  simp only [nq, nrm, Mproj, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  simp only [e1, e2]
  ring

lemma rot_sq (α u v μ : ℝ) (p q : Fin 2 → ℝ) :
    nq (μ • Trans u v (Rot α *ᵥ p) - μ • Trans u v (Rot α *ᵥ q)) = μ ^ 2 * nq (p - q) := by
  have h1 := sin_sq_add_cos_sq α
  simp only [nq, OMA.S_arxiv_2509_08190_c2.Trans, Rot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (μ ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) * h1

lemma vt_dist (i j : Fin 4) (h : i ≠ j) :
    (vt i 0 - vt j 0) ^ 2 + (vt i 1 - vt j 1) ^ 2 + (vt i 2 - vt j 2) ^ 2 = 3 := by
  have h1 := a2
  have h2 := b2
  unfold vt
  generalize √(3 / 4 : ℝ) = a at *
  generalize √(1 / 8 : ℝ) = b at *
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (simp; nlinarith)

lemma factor_le (x : Fin 7 → ℝ) (μ : ℝ) (hμ : μ ∈ factors tetrahedron x) : μ ≤ √10 / 3 := by
  obtain ⟨h0, hsub⟩ := hμ
  have h1 := a2
  have h2 := b2
  have t1 := sin_sq_add_cos_sq (x 2)
  have t2 := sin_sq_add_cos_sq (x 3)
  obtain ⟨i, j, hij, hne⟩ := close_pair (fun i => nrm (x 2) (x 3) (vt i))
    (by simp only [nrm, vt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
    (by
      simp only [nrm, vt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have e : cos (x 3) ^ 2 + (sin (x 2) * sin (x 3)) ^ 2 + (cos (x 2) * sin (x 3)) ^ 2 = 1 := by
        linear_combination (sin (x 3) ^ 2) * t1 + t2
      linear_combination (3 / 2) * e + (2 * cos (x 3) ^ 2) * h1 +
        (12 * (cos (x 2) * sin (x 3)) ^ 2) * h2)
  obtain ⟨p, hp, hpe⟩ := hsub ⟨vt i, vt_mem i, rfl⟩
  obtain ⟨q, hq, hqe⟩ := hsub ⟨vt j, vt_mem j, rfl⟩
  have e1 := rot_sq (x 4) (x 0) (x 1) μ (Mproj (x 2) (x 3) *ᵥ vt i) (Mproj (x 2) (x 3) *ᵥ vt j)
  simp only at hpe hqe hij
  rw [← hpe, ← hqe, proj_sq, proj_sq, vt_dist i j hne] at e1
  have e2 := diam hp hq
  have e3 : μ ^ 2 * (27 / 10) ≤ 3 := by
    have : μ ^ 2 * (27 / 10) ≤ μ ^ 2 * (3 - (nrm (x 2) (x 3) (vt i) - nrm (x 2) (x 3) (vt j)) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith [sq_nonneg (nrm (x 5) (x 6) p - nrm (x 5) (x 6) q)]
  have e4 : μ * 3 ≤ √10 := le_sqrt_of_sq_le (by nlinarith)
  linarith

lemma zero_mem_tet : (0 : Fin 3 → ℝ) ∈ tetrahedron := by
  have hc : Convex ℝ tetrahedron := convex_convexHull ℝ _
  have h1 := hc (vt_mem 0) (vt_mem 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := hc (vt_mem 2) (vt_mem 3) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h3 := hc h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert h3 using 1
  ext k
  fin_cases k <;> simp [vt] <;> ring

lemma zero_mem_factors (x : Fin 7 → ℝ) : (0 : ℝ) ∈ factors tetrahedron x := by
  refine ⟨le_rfl, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact ⟨0, zero_mem_tet, by simp⟩

end NT2509

open NT2509 OMA.S_arxiv_2509_08190_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_08190_c2.main := by
  have hb : ∀ y ∈ Set.range (fun x => sSup (factors tetrahedron x)), y ≤ √10 / 3 := by
    rintro _ ⟨x, rfl⟩
    exact csSup_le ⟨0, zero_mem_factors x⟩ (factor_le x)
  exact ⟨fun x => ⟨zero_mem_factors x, factor_le x⟩, ⟨_, hb⟩, csSup_le (Set.range_nonempty _) hb⟩
