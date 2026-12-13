import OMAStatements.S_mo_39888
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_39888

theorem x214w8_hd1 (m : ℕ) (a c q : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => a * ((s : ℂ) * c + q) ^ m)
      (a * ((m : ℂ) * ((s : ℂ) * c + q) ^ (m - 1) * c)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
    simpa using (hasDerivAt_id s).ofReal_comp
  have h2 := (((h1.mul_const c).add_const q).pow m).const_mul a
  simp only [one_mul] at h2; exact h2

theorem x214w8_hdL (L : ℂ →L[ℝ] ℝ) (m : ℕ) (a c q : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => L (a * ((s : ℂ) * c + q) ^ m))
      (L (a * ((m : ℂ) * ((s : ℂ) * c + q) ^ (m - 1) * c))) s :=
  L.hasFDerivAt.comp_hasDerivAt s (x214w8_hd1 m a c q s)

theorem x214w8_d2 (L : ℂ →L[ℝ] ℝ) (n : ℕ) (c q : ℂ) (s0 : ℝ) :
    deriv (fun s' => deriv (fun s : ℝ => L (1 * ((s : ℂ) * c + q) ^ n)) s') s0 =
      L (((n : ℂ) * c) * (((n - 1 : ℕ) : ℂ) * ((s0 : ℂ) * c + q) ^ (n - 1 - 1) * c)) := by
  have e1 : (fun s' => deriv (fun s : ℝ => L (1 * ((s : ℂ) * c + q) ^ n)) s') =
      fun s' : ℝ => L (((n : ℂ) * c) * ((s' : ℂ) * c + q) ^ (n - 1)) := by
    funext s'
    rw [(x214w8_hdL L n 1 c q s').deriv]
    congr 1; ring
  rw [e1]
  exact (x214w8_hdL L (n - 1) ((n : ℂ) * c) c q s0).deriv

theorem x214w8_harm (L : ℂ →L[ℝ] ℝ) (n : ℕ) (x y : ℝ) :
    deriv (fun x' => deriv (fun x'' : ℝ => L (((x'' : ℂ) + (y : ℂ) * Complex.I) ^ n)) x') x +
    deriv (fun y' => deriv (fun y'' : ℝ => L (((x : ℂ) + (y'' : ℂ) * Complex.I) ^ n)) y') y
      = 0 := by
  have e1 : (fun x'' : ℝ => L (((x'' : ℂ) + (y : ℂ) * Complex.I) ^ n)) =
      fun s : ℝ => L (1 * ((s : ℂ) * 1 + (y : ℂ) * Complex.I) ^ n) := by
    funext s; congr 1; ring
  have e2 : ∀ x : ℝ, (fun y'' : ℝ => L (((x : ℂ) + (y'' : ℂ) * Complex.I) ^ n)) =
      fun s : ℝ => L (1 * ((s : ℂ) * Complex.I + (x : ℂ)) ^ n) := by
    intro x; funext s; congr 1; ring
  simp only [e1, e2]
  rw [x214w8_d2, x214w8_d2, ← map_add]
  have hw : (y : ℂ) * Complex.I + x = (x : ℂ) * 1 + y * Complex.I := by ring
  rw [hw]
  convert map_zero L using 2
  linear_combination ((n : ℂ) * ((n - 1 : ℕ) : ℂ) *
    ((x : ℂ) * 1 + y * Complex.I) ^ (n - 1 - 1)) * Complex.I_sq

theorem x214w8_hom (n : ℕ) (t x y : ℝ) :
    ((((t * x : ℝ) : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I) ^ n) =
      ((t ^ n : ℝ) : ℂ) * (((x : ℂ) + (y : ℂ) * Complex.I) ^ n) := by
  push_cast
  rw [show (t : ℂ) * x + t * y * Complex.I = t * (x + y * Complex.I) by ring, mul_pow]

theorem OMA.solution : type_of% @OMA.S_mo_39888.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x y
    simp only [harmRe]; rw [x214w8_hom, Complex.re_ofReal_mul]
  · intro t x y
    simp only [harmIm]; rw [x214w8_hom, Complex.im_ofReal_mul]
  · intro x y
    exact x214w8_harm Complex.reCLM n x y
  · intro x y
    exact x214w8_harm Complex.imCLM n x y
