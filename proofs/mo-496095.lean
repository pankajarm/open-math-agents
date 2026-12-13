import OMAStatements.S_mo_496095
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_496095

theorem OMA.x212w7_rI_re {n : ℕ} (u v : Fin (n + 1) → ℂ) :
    rInner u v = (∑ j, u j * starRingEnd ℂ (v j)).re := by
  unfold rInner; rw [Complex.re_sum]

theorem OMA.x212w7_rI_symm {n : ℕ} (u v : Fin (n + 1) → ℂ) : rInner u v = rInner v u := by
  unfold rInner; congr 1; funext j; simp [Complex.mul_re]; ring

theorem OMA.x212w7_rI_self {n : ℕ} (u : Fin (n + 1) → ℂ) : rInner u u = normSqVec u := by
  unfold rInner normSqVec; congr 1; funext j
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem OMA.x212w7_rI_comb {n : ℕ} (a b : ℝ) (u w v : Fin (n + 1) → ℂ) :
    rInner (fun j => (a : ℂ) * u j + (b : ℂ) * w j) v = a * rInner u v + b * rInner w v := by
  unfold rInner
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1; funext j
  rw [add_mul, Complex.add_re, mul_assoc, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

theorem OMA.x212w7_rI_subsmul {n : ℕ} (a : ℝ) (u w v : Fin (n + 1) → ℂ) :
    rInner (fun j => u j - (a : ℂ) * w j) v = rInner u v - a * rInner w v := by
  unfold rInner
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; funext j
  rw [sub_mul, Complex.sub_re, mul_assoc, Complex.re_ofReal_mul]

theorem OMA.x212w7_alg (A g₁ g₂ r₁ r₂ : ℝ) (hA : 0 < A) (hB : 0 < A - (g₁ ^ 2 + g₂ ^ 2)) :
    let c₁ := ((A - g₂ ^ 2) * r₁ + g₁ * g₂ * r₂) / (A * (A - (g₁ ^ 2 + g₂ ^ 2)))
    let c₂ := (g₁ * g₂ * r₁ + (A - g₁ ^ 2) * r₂) / (A * (A - (g₁ ^ 2 + g₂ ^ 2)))
    c₁ * (A - g₁ * g₁) + c₂ * (0 - g₂ * g₁) = r₁ ∧
    c₁ * (0 - g₁ * g₂) + c₂ * (A - g₂ * g₂) = r₂ ∧
    c₁ * r₁ + c₂ * r₂ ≤ (r₁ ^ 2 + r₂ ^ 2) / (A - (g₁ ^ 2 + g₂ ^ 2)) := by
  intro c₁ c₂
  have hD : A * (A - (g₁ ^ 2 + g₂ ^ 2)) ≠ 0 := (mul_pos hA hB).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [c₁, c₂]; field_simp; ring
  · simp only [c₁, c₂]; field_simp; ring
  · have key : c₁ * r₁ + c₂ * r₂ = ((A - g₂ ^ 2) * r₁ ^ 2 + 2 * g₁ * g₂ * r₁ * r₂ +
        (A - g₁ ^ 2) * r₂ ^ 2) / (A * (A - (g₁ ^ 2 + g₂ ^ 2))) := by
      simp only [c₁, c₂]; field_simp; ring
    rw [key, div_le_div_iff₀ (mul_pos hA hB) hB]
    have hQ : (A - g₂ ^ 2) * r₁ ^ 2 + 2 * g₁ * g₂ * r₁ * r₂ + (A - g₁ ^ 2) * r₂ ^ 2 ≤
        A * (r₁ ^ 2 + r₂ ^ 2) := by nlinarith [sq_nonneg (g₂ * r₁ - g₁ * r₂)]
    have := mul_le_mul_of_nonneg_right hQ hB.le
    nlinarith

theorem OMA.x212w7_r_bound (h₁ h₂ g₁ g₂ N : ℝ) (hN : 0 ≤ N) (hh : h₁ ^ 2 + h₂ ^ 2 ≤ 36 * N ^ 2)
    (hg : g₁ ^ 2 + g₂ ^ 2 ≤ 1) :
    (-h₁ + N * g₁) ^ 2 + (-h₂ + N * g₂) ^ 2 ≤ 49 * N ^ 2 := by
  have hP : (h₁ * g₁ + h₂ * g₂) ^ 2 ≤ 36 * N ^ 2 := by
    have : (h₁ * g₁ + h₂ * g₂) ^ 2 ≤ (h₁ ^ 2 + h₂ ^ 2) * (g₁ ^ 2 + g₂ ^ 2) := by
      nlinarith [sq_nonneg (h₁ * g₂ - h₂ * g₁)]
    nlinarith [sq_nonneg h₁, sq_nonneg h₂, sq_nonneg g₁, sq_nonneg g₂]
  have hP' : -(6 * N) ≤ h₁ * g₁ + h₂ * g₂ := by
    nlinarith [sq_nonneg (h₁ * g₁ + h₂ * g₂ + 6 * N)]
  nlinarith

set_option maxHeartbeats 1000000 in
theorem OMA.x212w7_core (n : ℕ) (z : Fin (n + 1) → ℂ) (hz : normSqVec z = 1)
    (hcon : (∑ j : Fin n, (z j.castSucc) ^ 2) + (z (Fin.last n)) ^ 3 = 0) :
    let n₁ := gradF z
    let n₂ := fun j => Complex.I * gradF z j
    let t := ‖z (Fin.last n)‖ ^ 2
    let A := 9 * t ^ 2 - 4 * t + 4
    let B := A - t ^ 3
    let g₁ := rInner n₁ z
    let g₂ := rInner n₂ z
    (32 / 9 : ℝ) ≤ A ∧
    (23 / 9 : ℝ) ≤ B ∧
    rInner n₁ n₁ = A ∧
    rInner n₂ n₂ = A ∧
    rInner n₁ n₂ = 0 ∧
    g₁ ^ 2 + g₂ ^ 2 = t ^ 3 ∧
    A * (A - (g₁ ^ 2 + g₂ ^ 2)) = A * B ∧
    ∀ v : Fin (n + 1) → ℂ,
      ∃ II_S II_C : Fin (n + 1) → ℂ,
        (∃ c₁ c₂ : ℝ, ∀ j,
          II_S j = (c₁ : ℂ) * (n₁ j - (g₁ : ℂ) * z j) + (c₂ : ℂ) * (n₂ j - (g₂ : ℂ) * z j)) ∧
        (∀ j, II_C j = II_S j - (normSqVec v : ℂ) * z j) ∧
        rInner II_S z = 0 ∧
        rInner II_C z = -normSqVec v ∧
        rInner II_C n₁ = -(hessF z v).re ∧
        rInner II_C n₂ = -(hessF z v).im ∧
        normSqVec II_S ≤ (441 / 23 : ℝ) * (normSqVec v) ^ 2 ∧
        normSqVec II_C ≤ (464 / 23 : ℝ) * (normSqVec v) ^ 2 := by
  intro n₁ n₂ t A B g₁ g₂
  -- basic facts
  have hzsplit : (∑ j : Fin n, ‖z j.castSucc‖ ^ 2) + t = 1 := by
    rw [← hz]; unfold normSqVec; rw [Fin.sum_univ_castSucc]
  have hS0 : 0 ≤ ∑ j : Fin n, ‖z j.castSucc‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by linarith
  have hzl : ‖z (Fin.last n)‖ ≤ 1 := by
    have h0 := norm_nonneg (z (Fin.last n))
    have : ‖z (Fin.last n)‖ ^ 2 ≤ 1 := ht1
    nlinarith
  have hn1n1 : rInner n₁ n₁ = A := by
    rw [OMA.x212w7_rI_self]
    unfold normSqVec
    rw [Fin.sum_univ_castSucc]
    simp only [n₁, gradF, Fin.snoc_castSucc, Fin.snoc_last, norm_mul, norm_pow,
      Complex.norm_conj]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    have h3 : ‖(3 : ℂ)‖ = 3 := by simp
    rw [h2, h3]
    have : ∑ j : Fin n, (2 * ‖z j.castSucc‖) ^ 2 = 4 * ∑ j : Fin n, ‖z j.castSucc‖ ^ 2 := by
      rw [Finset.mul_sum]; congr 1; funext j; ring
    rw [this]
    have ht : t = ‖z (Fin.last n)‖ ^ 2 := rfl
    simp only [A]
    rw [ht] at hzsplit ⊢
    nlinarith
  have hn2n2 : rInner n₂ n₂ = A := by
    rw [← hn1n1, OMA.x212w7_rI_self, OMA.x212w7_rI_self]
    unfold normSqVec
    congr 1; funext j
    simp [n₂, n₁]
  have hn1n2 : rInner n₁ n₂ = 0 := by
    unfold rInner
    apply Finset.sum_eq_zero
    intro j _
    simp only [n₂, map_mul, Complex.conj_I]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hn2n1 : rInner n₂ n₁ = 0 := by rw [OMA.x212w7_rI_symm, hn1n2]
  -- the key complex sum
  have hsum : ∑ j, gradF z j * starRingEnd ℂ (z j) = starRingEnd ℂ (z (Fin.last n) ^ 3) := by
    rw [Fin.sum_univ_castSucc]
    simp only [gradF, Fin.snoc_castSucc, Fin.snoc_last]
    have hc : ∑ j : Fin n, (z j.castSucc) ^ 2 = -(z (Fin.last n)) ^ 3 := by
      linear_combination hcon
    have : ∑ j : Fin n, 2 * starRingEnd ℂ (z j.castSucc) * starRingEnd ℂ (z j.castSucc) =
        starRingEnd ℂ (2 * ∑ j : Fin n, (z j.castSucc) ^ 2) := by
      rw [map_mul, map_sum, Finset.mul_sum]
      congr 1; funext j
      rw [map_pow, map_ofNat]; ring
    rw [this, hc]
    simp only [map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hg1 : g₁ = (z (Fin.last n) ^ 3).re := by
    simp only [g₁, n₁]
    rw [OMA.x212w7_rI_re, hsum, Complex.conj_re]
  have hg2 : g₂ = (z (Fin.last n) ^ 3).im := by
    simp only [g₂, n₂, n₁]
    rw [OMA.x212w7_rI_re]
    have : ∑ j, Complex.I * gradF z j * starRingEnd ℂ (z j) =
        Complex.I * ∑ j, gradF z j * starRingEnd ℂ (z j) := by
      rw [Finset.mul_sum]; congr 1; funext j; ring
    rw [this, hsum, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring
  have hgg : g₁ ^ 2 + g₂ ^ 2 = t ^ 3 := by
    rw [hg1, hg2]
    have : (z (Fin.last n) ^ 3).re ^ 2 + (z (Fin.last n) ^ 3).im ^ 2 = ‖z (Fin.last n) ^ 3‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this, norm_pow]
    simp only [t]; ring
  have hA : (32 / 9 : ℝ) ≤ A := by simp only [A]; nlinarith [sq_nonneg (t - 2 / 9)]
  have hB : (23 / 9 : ℝ) ≤ B := by
    simp only [B, A]
    nlinarith [sq_nonneg (t - 1 / 4), mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.2 ht1)]
  have hBeq : B = A - (g₁ ^ 2 + g₂ ^ 2) := by rw [hgg]
  refine ⟨hA, hB, hn1n1, hn2n2, hn1n2, hgg, by rw [hgg], ?_⟩
  intro v
  -- inner products with z
  have hzz : rInner z z = 1 := by rw [OMA.x212w7_rI_self, hz]
  have hzn1 : rInner z n₁ = g₁ := OMA.x212w7_rI_symm _ _
  have hzn2 : rInner z n₂ = g₂ := OMA.x212w7_rI_symm _ _
  set N := normSqVec v with hN
  set h := hessF z v with hh
  set r₁ := -h.re + N * g₁ with hr₁
  set r₂ := -h.im + N * g₂ with hr₂
  have hApos : 0 < A := by linarith
  have hBpos : 0 < A - (g₁ ^ 2 + g₂ ^ 2) := by rw [← hBeq]; linarith
  obtain ⟨e1, e2, e3⟩ := OMA.x212w7_alg A g₁ g₂ r₁ r₂ hApos hBpos
  set c₁ := ((A - g₂ ^ 2) * r₁ + g₁ * g₂ * r₂) / (A * (A - (g₁ ^ 2 + g₂ ^ 2))) with hc₁
  set c₂ := (g₁ * g₂ * r₁ + (A - g₁ ^ 2) * r₂) / (A * (A - (g₁ ^ 2 + g₂ ^ 2))) with hc₂
  let IIS : Fin (n + 1) → ℂ := fun j =>
    (c₁ : ℂ) * (n₁ j - (g₁ : ℂ) * z j) + (c₂ : ℂ) * (n₂ j - (g₂ : ℂ) * z j)
  let IIC : Fin (n + 1) → ℂ := fun j => IIS j - (N : ℂ) * z j
  have E1 : ∀ x, rInner IIS x = c₁ * (rInner n₁ x - g₁ * rInner z x) +
      c₂ * (rInner n₂ x - g₂ * rInner z x) := by
    intro x
    have := OMA.x212w7_rI_comb c₁ c₂ (fun j => n₁ j - (g₁ : ℂ) * z j)
      (fun j => n₂ j - (g₂ : ℂ) * z j) x
    rw [OMA.x212w7_rI_subsmul, OMA.x212w7_rI_subsmul] at this
    exact this
  have E2 : ∀ x, rInner IIC x = rInner IIS x - N * rInner z x := fun x =>
    OMA.x212w7_rI_subsmul N IIS z x
  have hSz : rInner IIS z = 0 := by
    rw [E1]; simp only [g₁, g₂] at hzz ⊢; rw [hzz]; ring
  have hSn1 : rInner IIS n₁ = r₁ := by
    rw [E1, hn1n1, hn2n1, hzn1]; exact e1
  have hSn2 : rInner IIS n₂ = r₂ := by
    rw [E1, hn1n2, hn2n2, hzn2]; exact e2
  have hSS : normSqVec IIS = c₁ * r₁ + c₂ * r₂ := by
    rw [← OMA.x212w7_rI_self, E1, OMA.x212w7_rI_symm n₁, OMA.x212w7_rI_symm n₂,
      OMA.x212w7_rI_symm z, hSn1, hSn2, hSz]
    ring
  have hCC : normSqVec IIC = normSqVec IIS + N ^ 2 := by
    have a2 : rInner IIS IIC = rInner IIS IIS - N * rInner z IIS := by
      rw [OMA.x212w7_rI_symm, E2]
    have a3 : rInner z IIC = rInner IIS z - N * rInner z z := by
      rw [OMA.x212w7_rI_symm, E2]
    have a4 : rInner z IIS = 0 := by rw [OMA.x212w7_rI_symm, hSz]
    rw [← OMA.x212w7_rI_self, ← OMA.x212w7_rI_self, E2, a2, a3, a4, hSz, hzz]
    ring
  -- hessian bound
  have hNnn : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hhess : ‖h‖ ≤ 6 * N := by
    have hNsplit : N = (∑ j : Fin n, ‖v j.castSucc‖ ^ 2) + ‖v (Fin.last n)‖ ^ 2 := by
      rw [hN]; unfold normSqVec; rw [Fin.sum_univ_castSucc]
    have hV0 : 0 ≤ ∑ j : Fin n, ‖v j.castSucc‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hh]; unfold hessF
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∑ j : Fin n, 2 * v j.castSucc ^ 2‖ ≤ 2 * ∑ j : Fin n, ‖v j.castSucc‖ ^ 2 := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      rw [Finset.mul_sum]; congr 1; funext j
      rw [norm_mul, norm_pow]; simp
    have h2 : ‖6 * z (Fin.last n) * v (Fin.last n) ^ 2‖ ≤ 6 * ‖v (Fin.last n)‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow]
      have : ‖(6 : ℂ)‖ = 6 := by simp
      rw [this]
      have := mul_le_mul_of_nonneg_right hzl (sq_nonneg ‖v (Fin.last n)‖)
      linarith
    rw [hNsplit]
    linarith
  have hhsq : h.re ^ 2 + h.im ^ 2 ≤ 36 * N ^ 2 := by
    have : h.re ^ 2 + h.im ^ 2 = ‖h‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this]
    have := norm_nonneg h
    nlinarith
  have hgle : g₁ ^ 2 + g₂ ^ 2 ≤ 1 := by
    rw [hgg]; exact pow_le_one₀ ht0 ht1
  have hr : r₁ ^ 2 + r₂ ^ 2 ≤ 49 * N ^ 2 := OMA.x212w7_r_bound _ _ _ _ _ hNnn hhsq hgle
  have hSbound : normSqVec IIS ≤ (441 / 23 : ℝ) * N ^ 2 := by
    rw [hSS]
    refine e3.trans ?_
    rw [← hBeq, div_le_iff₀ (by linarith)]
    have : 0 ≤ N ^ 2 := sq_nonneg N
    nlinarith
  refine ⟨IIS, IIC, ⟨c₁, c₂, fun j => rfl⟩, fun j => rfl, hSz, ?_, ?_, ?_, hSbound, ?_⟩
  · rw [E2, hSz, hzz]; ring
  · rw [E2, hSn1, hzn1, hr₁]; ring
  · rw [E2, hSn2, hzn2, hr₂]; ring
  · rw [hCC]; linarith

theorem OMA.solution : type_of% @OMA.S_mo_496095.main := by
  intro n _ z hz hcon
  exact OMA.x212w7_core n z hz hcon
