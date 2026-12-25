import OMAStatements.S_mo_456313
import Mathlib

namespace OMA_H_O
open OMA.S_mo_456313
open scoped Matrix

def sk (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, -z, y; z, 0, -x; -y, x, 0]

lemma sk_of (X : Matrix (Fin 3) (Fin 3) ℝ) (h : Xᵀ = -X) : ∃ x y z, X = sk x y z := by
  have e : ∀ i j, X j i = - X i j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa using this
  refine ⟨X 2 1, X 0 2, X 1 0, ?_⟩
  have h0 := e 0 0
  have h1 := e 1 1
  have h2 := e 2 2
  have h3 := e 1 0
  have h4 := e 2 1
  have h5 := e 0 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sk] <;> linarith

lemma sk_tr (x y z : ℝ) : (sk x y z)ᵀ = - sk x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sk]

lemma sk_pair (x y z : ℝ) : pairing (sk x y z) (sk x y z) = x^2+y^2+z^2 := by
  simp [pairing, sk, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  ring

lemma sk_res (x y z : ℝ) : resSO2 (sk x y z) = z := by
  simp [resSO2, pairing, sk, J3, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  try ring

lemma J3_sk : J3 = sk 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sk, J3]

lemma orb_sub (a : ℝ) (X) (hX : X ∈ coadjOrbit a) : Xᵀ = -X ∧ pairing X X = a ^ 2 := by
  obtain ⟨g, hg, rfl⟩ := hX
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hg
  have h1 : gᵀ * g = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hg.1
  constructor
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, J3_sk, sk_tr]
    simp [Matrix.mul_assoc]
  · have h2 : g * (a • J3) * gᵀ * (g * (a • J3) * gᵀ) = g * ((a • J3) * (a • J3) * gᵀ) := by
      calc _ = g * (a • J3) * (gᵀ * g) * (a • J3) * gᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]
    unfold pairing
    rw [h2, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one]
    have := sk_pair 0 0 1
    rw [← J3_sk] at this
    unfold pairing at this
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    linear_combination a^2 * this

lemma unit_orb (a x y z : ℝ) (h : x^2+y^2+z^2 = 1) : sk (a*x) (a*y) (a*z) ∈ coadjOrbit a := by
  by_cases hz : 1 + z = 0
  · have hz' : z = -1 := by linarith
    subst hz'
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx hy
    refine ⟨!![1,0,0;0,-1,0;0,0,-1], ?_, ?_⟩
    · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose]
      · simp [Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sk, J3, Matrix.mul_apply, Fin.sum_univ_three]
  · obtain ⟨t, ht⟩ : ∃ t, t * (1+z) = 1 := ⟨(1+z)⁻¹, inv_mul_cancel₀ hz⟩
    have k : t*(x^2+y^2) = 1 - z := by linear_combination t*h + (1-z)*ht
    refine ⟨!![1-x^2*t, -(x*y*t), x; -(x*y*t), 1-y^2*t, y; -x, -y, z], ?_, ?_⟩
    · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose]
        · linear_combination x^2*t*k - x^2*ht
        · linear_combination x*y*t*k - x*y*ht
        · linear_combination x*k
        · linear_combination x*y*t*k - x*y*ht
        · linear_combination y^2*t*k - y^2*ht
        · linear_combination y*k
        · linear_combination x*k
        · linear_combination y*k
        · linear_combination h
      · simp [Matrix.det_fin_three]
        linear_combination h - z*k
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sk, J3, Matrix.mul_apply, Fin.sum_univ_three] <;>
        first
        | ring1
        | linear_combination a*k
        | linear_combination -a*k

lemma orb_eq (a : ℝ) (_ : 0 ≤ a) : coadjOrbit a = {X | Xᵀ = -X ∧ pairing X X = a ^ 2} := by
  ext X
  refine ⟨orb_sub a X, ?_⟩
  rintro ⟨h1, h2⟩
  obtain ⟨x, y, z, rfl⟩ := sk_of X h1
  rw [sk_pair] at h2
  by_cases ha : a = 0
  · subst ha
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx hy hz
    simpa using unit_orb 0 0 0 1 (by norm_num)
  · have := unit_orb a (x/a) (y/a) (z/a) (by field_simp; linarith)
    rwa [mul_div_cancel₀ _ ha, mul_div_cancel₀ _ ha, mul_div_cancel₀ _ ha] at this

lemma im_eq (a : ℝ) (ha : 0 ≤ a) : resSO2 '' coadjOrbit a = Set.Icc (-a) a := by
  rw [orb_eq a ha]
  ext b
  constructor
  · rintro ⟨X, ⟨h1, h2⟩, rfl⟩
    obtain ⟨x, y, z, rfl⟩ := sk_of X h1
    rw [sk_pair] at h2
    rw [sk_res]
    exact abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x, sq_nonneg y]) ha)
  · rintro ⟨h1, h2⟩
    refine ⟨sk (Real.sqrt (a^2-b^2)) 0 b, ⟨sk_tr _ _ _, ?_⟩, sk_res _ _ _⟩
    rw [sk_pair, Real.sq_sqrt (by nlinarith)]
    ring

lemma fib (x y u v z : ℝ) (h : x^2+y^2 = u^2+v^2) :
    ∃ k ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      sk u v z = embSO2 k * sk x y z * (embSO2 k)ᵀ := by
  obtain ⟨c, s, h1, h2, h3⟩ : ∃ c s : ℝ, c^2+s^2 = 1 ∧ u = c*x - s*y ∧ v = s*x + c*y := by
    by_cases hr : x^2+y^2 = 0
    · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      exact ⟨1, 0, by norm_num, by simp [hx, hu], by simp [hy, hv]⟩
    · refine ⟨(x*u+y*v)/(x^2+y^2), (x*v-y*u)/(x^2+y^2), ?_, ?_, ?_⟩
      · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr)]
        linear_combination -(x^2+y^2)*h
      · field_simp
        ring
      · field_simp
        ring
  refine ⟨!![c, -s; s, c], ?_, ?_⟩
  · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose] <;>
        first
        | ring1
        | linear_combination h1
    · simp [Matrix.det_fin_two]
      linear_combination h1
  · subst h2 h3
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sk, embSO2, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
      | ring1
      | linear_combination z*h1
      | linear_combination -z*h1

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_456313.main := by
  refine ⟨orb_eq, im_eq, ?_, ?_⟩
  · intro a b
    rw [im_eq _ (Nat.cast_nonneg a), Set.mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · intro a X hX Y hY hXY
    obtain ⟨h1, h2⟩ := orb_sub a X hX
    obtain ⟨h3, h4⟩ := orb_sub a Y hY
    obtain ⟨x, y, z, rfl⟩ := sk_of X h1
    obtain ⟨u, v, w, rfl⟩ := sk_of Y h3
    rw [sk_res, sk_res] at hXY
    subst hXY
    rw [sk_pair] at h2 h4
    exact fib x y u v z (by linarith)
