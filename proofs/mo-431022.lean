import OMAStatements.S_mo_431022
import Mathlib

namespace OMA.W246M

open Matrix
open scoped ComplexOrder

lemma idem {n : ℕ} (h : Matrix (Fin n) (Fin n) ℂ) (hp : h.PosSemidef) (m : ℕ) (hm : 1 ≤ m)
    (hh : h ^ (2 * m) = h ^ m) : h * h = h := by
  set φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hp.1.eigenvectorUnitary
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal (RCLike.ofReal ∘ hp.1.eigenvalues) with hDdef
  have hs : h = φ D := hp.1.spectral_theorem
  have hD : D ^ (2 * m) = D ^ m := by
    apply φ.injective
    calc φ (D ^ (2 * m)) = (φ D) ^ (2 * m) := map_pow φ D _
      _ = (φ D) ^ m := by rw [← hs]; exact hh
      _ = φ (D ^ m) := (map_pow φ D _).symm
  have hD2 : D * D = D := by
    rw [hDdef, diagonal_pow, diagonal_pow] at hD
    have hD' := diagonal_injective hD
    rw [hDdef, diagonal_mul_diagonal]
    congr 1
    funext i
    have hi := congrFun hD' i
    simp only [Pi.pow_apply, Function.comp_apply] at hi ⊢
    have hi' : (hp.1.eigenvalues i) ^ (2 * m) = (hp.1.eigenvalues i) ^ m := by
      exact_mod_cast hi
    have hnn : 0 ≤ hp.1.eigenvalues i := hp.eigenvalues_nonneg i
    have key : hp.1.eigenvalues i * hp.1.eigenvalues i = hp.1.eigenvalues i := by
      have hfac : (hp.1.eigenvalues i) ^ m * ((hp.1.eigenvalues i) ^ m - 1) = 0 := by
        rw [mul_sub, ← pow_add, ← two_mul, hi']
        ring
      rcases mul_eq_zero.mp hfac with h0 | h1
      · have : hp.1.eigenvalues i = 0 := pow_eq_zero_iff (by omega) |>.mp h0
        rw [this]
        ring
      · have h1' : (hp.1.eigenvalues i) ^ m = 1 := by linarith
        have : hp.1.eigenvalues i = 1 := (pow_eq_one_iff_of_nonneg hnn (by omega)).mp h1'
        rw [this]
        ring
    exact_mod_cast key
  rw [hs, ← map_mul, hD2]

lemma fixx {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ)
    (hpp0 : x * (xᴴ * (x * xᴴ)) = x * xᴴ) : x * xᴴ * x = x := by
  have hA : (x * xᴴ * x - x) * (x * xᴴ * x - x)ᴴ = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, sub_mul,
      mul_sub, mul_assoc, hpp0]
    abel
  exact sub_eq_zero.mp (self_mul_conjTranspose_eq_zero.mp hA)

lemma comm {n : ℕ} (p q : Matrix (Fin n) (Fin n) ℂ) (hpH : pᴴ = p) (hqH : qᴴ = q)
    (hpp : ∀ W, p * (p * W) = p * W) (hqq : ∀ W, q * (q * W) = q * W)
    (R : p * (q * (p * (q * p))) = p * (q * p)) : p * q = q * p := by
  have hB : (q * p - p * q * p)ᴴ * (q * p - p * q * p) = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, hpH, hqH, sub_mul, mul_sub, mul_assoc,
      hpp, hqq, R]
    abel
  have hqp : q * p = p * q * p := sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hB)
  have h2 := congrArg conjTranspose hqp
  simp only [conjTranspose_mul, hpH, hqH] at h2
  rw [h2, hqp, mul_assoc]
  exact hpp _

end OMA.W246M

open Matrix in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_431022.main := by
  intro n S hmul hstar hper x hx y hy
  have L : ∀ z ∈ S, (z * zᴴ) * (z * zᴴ) = z * zᴴ := by
    intro z hz
    obtain ⟨m, hm, h⟩ := hper _ (hmul z hz _ (hstar z hz))
    exact OMA.W246M.idem _ (posSemidef_self_mul_conjTranspose z) m hm h
  have L' : ∀ z ∈ S, ∀ W, z * zᴴ * (z * zᴴ * W) = z * zᴴ * W := by
    intro z hz W
    rw [← mul_assoc (z * zᴴ), L z hz]
  refine ⟨?_, ?_⟩
  · apply OMA.W246M.fixx x
    · have := L x hx
      simpa only [mul_assoc] using this
  · have hpH : (x * xᴴ)ᴴ = x * xᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have hqH : (y * yᴴ)ᴴ = y * yᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have hpS : x * xᴴ ∈ S := hmul x hx _ (hstar x hx)
    have hqS : y * yᴴ ∈ S := hmul y hy _ (hstar y hy)
    have hr := L _ (hmul _ hpS _ hqS)
    generalize hp : x * xᴴ = p at hpH hpS hr L'
    generalize hq : y * yᴴ = q at hqH hqS hr L'
    have hpp : ∀ W, p * (p * W) = p * W := by
      have := L' x hx
      rw [hp] at this
      exact this
    have hqq : ∀ W, q * (q * W) = q * W := by
      have := L' y hy
      rw [hq] at this
      exact this
    have hpp0 : p * p = p := by simpa using hpp 1
    have hqq0 : q * q = q := by simpa using hqq 1
    apply OMA.W246M.comm p q hpH hqH hpp hqq
    simp only [conjTranspose_mul, hpH, hqH, mul_assoc, hpp, hqq] at hr
    exact hr

