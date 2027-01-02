import OMAStatements.S_mo_428953_c2
import Mathlib

/-! Gram-Schmidt for a positive definite Hermitian form over the Hamilton quaternions; lengths are normalised by the four squares theorem. -/

namespace QuatPol
open Matrix Quaternion OMA.S_mo_428953_c2

variable {g : ℕ}

lemma norm_surj (r : ℚ) (hr : 0 < r) : ∃ q : ℍ[ℚ], q * star q = (r : ℍ[ℚ]) ∧ q ≠ 0 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (r.num.toNat * r.den)
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hn : ((r.num.toNat : ℤ)) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hr.le)
  have h' : (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = r.num * r.den := by
    have : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) = r.num * r.den := by rw [h]; push_cast; rw [hn]
    exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) this
  have hr' : r.num = r * r.den := (Rat.mul_den_eq_num r).symm
  obtain ⟨q, h1, h2, h3, h4⟩ : ∃ q : ℍ[ℚ], q.re = a / r.den ∧ q.imI = b / r.den ∧ q.imJ = c / r.den ∧ q.imK = d / r.den :=
    ⟨⟨a / r.den, b / r.den, c / r.den, d / r.den⟩, rfl, rfl, rfl, rfl⟩
  have e : normSq q = r := by
    rw [normSq_def', h1, h2, h3, h4]
    simp only [div_pow, ← add_div]
    rw [h', hr']; field_simp
  refine ⟨q, ?_, ?_⟩
  · rw [self_mul_star, e]; norm_cast
  · intro h0; rw [h0, map_zero] at e; exact hr.ne e

/-- The form. -/
def B (H : Matrix (Fin g) (Fin g) ℍ[ℚ]) (u v : Fin g → ℍ[ℚ]) : ℍ[ℚ] := star u ⬝ᵥ (H *ᵥ v)

lemma B_sub_right (H : Matrix (Fin g) (Fin g) ℍ[ℚ]) (u v w) : B H u (v - w) = B H u v - B H u w := by
  simp [B, Matrix.mulVec_sub]

lemma B_sum_right {ι : Type} (s : Finset ι) (H : Matrix (Fin g) (Fin g) ℍ[ℚ]) (u) (v : ι → Fin g → ℍ[ℚ]) :
    B H u (∑ i ∈ s, v i) = ∑ i ∈ s, B H u (v i) := by
  simp [B, Matrix.mulVec_sum, dotProduct_sum]

lemma B_mul_right (H : Matrix (Fin g) (Fin g) ℍ[ℚ]) (u v) (c : ℍ[ℚ]) :
    B H u (fun t => v t * c) = B H u v * c := by
  simp only [B, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]

lemma B_star (H : Matrix (Fin g) (Fin g) ℍ[ℚ]) (hH : Hᴴ = H) (u v) : star (B H u v) = B H v u := by
  have h : ∀ i j, star (H i j) = H j i := fun i j => by rw [← Matrix.conjTranspose_apply, hH]
  simp only [B, dotProduct, Matrix.mulVec, star_sum, star_mul, Pi.star_apply, star_star, Finset.mul_sum,
    Finset.sum_mul, h, mul_assoc]
  exact Finset.sum_comm

lemma notSurj {k : ℕ} (hk : k < g) (x : Fin k → Fin g → ℍ[ℚ]) :
    ∃ z : Fin g → ℍ[ℚ], ∀ c : Fin k → ℍ[ℚ], z ≠ ∑ i, fun t => x i t * c i := by
  by_contra hcon
  push Not at hcon
  let L : (Fin k → ℍ[ℚ]) →ₗ[ℚ] (Fin g → ℍ[ℚ]) :=
    { toFun := fun c => ∑ i, fun t => x i t * c i
      map_add' := fun c d => by funext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r c => by funext t; simp [Finset.smul_sum] }
  have hs : Function.Surjective L := fun z => by
    obtain ⟨c, hc⟩ := hcon z; exact ⟨c, hc.symm⟩
  have := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at this
  simp [Quaternion.finrank_eq_four] at this
  omega

lemma ortho (H : Matrix (Fin g) (Fin g) ℍ[ℚ]) (hH : IsPol H) (k : ℕ) (hk : k ≤ g) :
    ∃ x : Fin k → Fin g → ℍ[ℚ], ∀ i j, B H (x i) (x j) = if i = j then 1 else 0 := by
  induction k with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih (by omega)
    obtain ⟨z, hz⟩ := notSurj (by omega) x
    set y : Fin g → ℍ[ℚ] := z - ∑ i, fun t => x i t * B H (x i) z with hy
    have hy0 : y ≠ 0 := fun h => hz _ (sub_eq_zero.1 h)
    have hxy : ∀ i, B H (x i) y = 0 := fun i => by
      rw [hy, B_sub_right, B_sum_right]
      simp [B_mul_right, hx]
    have hpos := hH.2 y hy0
    have hre : B H y y = ((B H y y).re : ℍ[ℚ]) := Quaternion.star_eq_self.1 (B_star H hH.1 y y)
    obtain ⟨q, hq, hq0⟩ := norm_surj _ hpos
    have hqq : B H y y = q * star q := by rw [hq]; exact hre
    let y' : Fin g → ℍ[ℚ] := fun t => y t * (star q)⁻¹
    have h1 : ∀ i, B H (x i) y' = 0 := fun i => by rw [B_mul_right, hxy, zero_mul]
    have h2 : ∀ i, B H y' (x i) = 0 := fun i => by rw [← B_star H hH.1, h1, star_zero]
    have hsq : star q ≠ 0 := star_ne_zero.2 hq0
    have h3 : B H y' y' = 1 := by
      have a1 : B H y' y = star q := by
        rw [← B_star H hH.1, B_mul_right, hqq, mul_assoc, mul_inv_cancel₀ hsq, mul_one]
      rw [B_mul_right, a1, mul_inv_cancel₀ hsq]
    refine ⟨Fin.snoc x y', fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [h3]
    · simp [h2, (Fin.castSucc_lt_last j).ne']
    · simp [h1, (Fin.castSucc_lt_last i).ne]
    · simp [hx]

lemma diag (H : Matrix (Fin g) (Fin g) ℍ[ℚ]) (hH : IsPol H) :
    ∃ P : Matrix (Fin g) (Fin g) ℍ[ℚ], Pᴴ * H * P = 1 ∧ P * (Pᴴ * H) = 1 := by
  obtain ⟨x, hx⟩ := ortho H hH g le_rfl
  have h : (Matrix.of fun i j => x j i)ᴴ * H * (Matrix.of fun i j => x j i) = 1 := by
    ext1 i j
    rw [Matrix.one_apply, ← hx i j, Matrix.mul_assoc]
    rfl
  exact ⟨_, h, mul_eq_one_symm h⟩

lemma clear (A : Matrix (Fin g) (Fin g) ℍ[ℚ]) : ∃ k : ℕ, 0 < k ∧ ∀ i j, (k • A) i j ∈ Hurwitz := by
  classical
  let k : ℕ := ∏ x : Fin g × Fin g, ((A x.1 x.2).re.den * (A x.1 x.2).imI.den * (A x.1 x.2).imJ.den * (A x.1 x.2).imK.den)
  refine ⟨k, Finset.prod_pos fun x _ => by positivity, fun i j => Or.inl ?_⟩
  have hd : ∀ q : ℚ, q.den ∣ k → ∃ a : ℤ, (k : ℚ) * q = a := by
    rintro q ⟨m, hm⟩
    refine ⟨m * q.num, ?_⟩
    rw [hm]; push_cast
    rw [mul_right_comm, mul_comm (q.den : ℚ), Rat.mul_den_eq_num, mul_comm]
  have hk := Finset.dvd_prod_of_mem (fun x : Fin g × Fin g =>
    ((A x.1 x.2).re.den * (A x.1 x.2).imI.den * (A x.1 x.2).imJ.den * (A x.1 x.2).imK.den)) (Finset.mem_univ (i, j))
  obtain ⟨a, ha⟩ := hd (A i j).re (Dvd.dvd.trans ⟨_, by simp only [mul_assoc]; rfl⟩ hk)
  obtain ⟨b, hb⟩ := hd (A i j).imI (Dvd.dvd.trans ⟨(A i j).re.den * (A i j).imJ.den * (A i j).imK.den, by ring⟩ hk)
  obtain ⟨c, hc⟩ := hd (A i j).imJ (Dvd.dvd.trans ⟨(A i j).re.den * (A i j).imI.den * (A i j).imK.den, by ring⟩ hk)
  obtain ⟨d, hd⟩ := hd (A i j).imK (Dvd.dvd.trans ⟨(A i j).re.den * (A i j).imI.den * (A i j).imJ.den, by ring⟩ hk)
  refine ⟨a, b, c, d, ?_⟩
  ext <;> simp [Matrix.smul_apply, ha, hb, hc, hd]

lemma key (H H' : Matrix (Fin g) (Fin g) ℍ[ℚ]) (hH : IsPol H) (hH' : IsPol H') :
    ∃ n : ℕ, 0 < n ∧ ∃ M, IsPolIsogeny H H' M n := by
  obtain ⟨P, hP, hP'⟩ := diag H hH
  obtain ⟨Q, hQ, hQ'⟩ := diag H' hH'
  set A := Q * (Pᴴ * H) with hA
  set A' := P * (Qᴴ * H') with hA'
  have h1 : A * A' = 1 := by
    rw [hA, hA', Matrix.mul_assoc, ← Matrix.mul_assoc (Pᴴ * H), hP, Matrix.one_mul, hQ']
  have h2 : A' * A = 1 := by
    rw [hA, hA', Matrix.mul_assoc, ← Matrix.mul_assoc (Qᴴ * H'), hQ, Matrix.one_mul, hP']
  have h3 : Aᴴ * H' * A = H := by
    have : Aᴴ = H * P * Qᴴ := by
      rw [hA]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.1]
    rw [this, hA]
    calc H * P * Qᴴ * H' * (Q * (Pᴴ * H)) = H * P * (Qᴴ * H' * Q) * (Pᴴ * H) := by simp only [Matrix.mul_assoc]
      _ = H * (P * (Pᴴ * H)) := by rw [hQ, Matrix.mul_one, Matrix.mul_assoc]
      _ = H := by rw [hP', Matrix.mul_one]
  obtain ⟨k, hk, hkA⟩ := clear A
  obtain ⟨l, hl, hlA⟩ := clear A'
  refine ⟨k * k, by positivity, k • A, hkA, ?_, l • A', hlA, k * l, by positivity, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul]
    simp only [star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h3]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, mul_comm]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, mul_comm]

lemma one_pol : IsPol (1 : Matrix (Fin g) (Fin g) ℍ[ℚ]) := by
  refine ⟨Matrix.conjTranspose_one, fun x hx => ?_⟩
  have e : (star x ⬝ᵥ ((1 : Matrix (Fin g) (Fin g) ℍ[ℚ]) *ᵥ x)).re = ∑ i, normSq (x i) := by
    rw [Matrix.one_mulVec, dotProduct]
    have h1 : ∀ i, star x i * x i = ((normSq (x i) : ℚ) : ℍ[ℚ]) := fun i => star_mul_self (x i)
    simp only [h1]
    have h2 := map_sum (algebraMap ℚ ℍ[ℚ]) (fun i => normSq (x i)) Finset.univ
    simp only [Quaternion.algebraMap_def] at h2
    exact (congrArg (fun q : ℍ[ℚ] => q.re) h2.symm).trans (Quaternion.re_coe _)
  rw [e]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun i _ => normSq_nonneg) ⟨i, Finset.mem_univ _, lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.2 hi).symm⟩

end QuatPol

theorem OMA.solution : type_of% @OMA.S_mo_428953_c2.main :=
  ⟨fun _ H H' h h' => QuatPol.key H H' h h', fun _ H h => QuatPol.key H 1 h QuatPol.one_pol⟩
