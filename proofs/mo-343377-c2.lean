import OMAStatements.S_mo_343377_c2
import Mathlib

namespace P343377
open OMA.S_mo_343377_c2
open Matrix hiding J zpow_mul inv_zpow

lemma w_ne (z : ℂˣ) : w z ≠ 0 := by
  unfold w
  exact div_ne_zero z.ne_zero (by simp)

lemma w_star (z : ℂˣ) : star (w z) = (w z)⁻¹ := by
  simp [w]

lemma w_mul (z z' : ℂˣ) : w (z * z') = w z * w z' := by
  simp only [w, Units.val_mul, map_mul]
  rw [mul_div_mul_comm]

lemma h_mul_inv (p q : ℕ) (k : ℤ) (z : ℂˣ) :
    h p q k z * fromBlocks ((w z ^ (k + 1))⁻¹ • 1) 0 0 ((w z ^ k)⁻¹ • 1) = 1 := by
  have h1 := zpow_ne_zero (k + 1) (w_ne z)
  have h2 := zpow_ne_zero k (w_ne z)
  simp [h, fromBlocks_multiply, smul_smul, h1, h2, mul_inv_cancel₀]

lemma h_inv (p q : ℕ) (k : ℤ) (z : ℂˣ) :
    (h p q k z)⁻¹ = fromBlocks ((w z ^ (k + 1))⁻¹ • 1) 0 0 ((w z ^ k)⁻¹ • 1) :=
  Matrix.inv_eq_right_inv (h_mul_inv p q k z)

lemma J_sq (p q : ℕ) : J p q * J p q = 1 := by simp [J, fromBlocks_multiply]

lemma h_shift (p q : ℕ) (k l : ℤ) (z : ℂˣ) : w z ^ (l - k) • h p q k z = h p q l z := by
  simp only [h, fromBlocks_smul, smul_smul, smul_zero, ← zpow_add₀ (w_ne z)]
  congr 3 <;> ring

lemma U_det (p q : ℕ) (g) (hg : g ∈ U p q) : IsUnit g.det := by
  have h1 : (J p q * gᴴ * J p q) * g = 1 := by
    have : gᴴ * J p q * g = J p q := hg
    calc _ = J p q * (gᴴ * J p q * g) := by simp only [mul_assoc]
      _ = 1 := by rw [this, J_sq]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one_right _ h1)

lemma shift_mem (p q : ℕ) (k l : ℤ) (φ) (hφ : φ ∈ X p q k) :
    (fun z => w z ^ (l - k) • φ z) ∈ X p q l := by
  obtain ⟨g, hg, h1⟩ := hφ
  refine ⟨g, hg, fun z => ?_⟩
  simp only [h1]
  rw [← h_shift p q k l z]
  simp

lemma h_det (p q : ℕ) (k : ℤ) (z : ℂˣ) : (h p q k z).det = w z ^ ((p + q) * k + p : ℤ) := by
  rw [h, det_fromBlocks_zero₂₁, det_smul, det_smul]
  simp only [Fintype.card_fin, det_one, mul_one]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (w_ne z)]
  congr 1; ring

lemma exists_w (n : ℤ) (hn : n ≠ 0) : ∃ z : ℂˣ, w z ^ n = -1 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨Units.mk0 (Complex.exp (Real.pi * Complex.I / (2 * n))) (Complex.exp_ne_zero _), ?_⟩
  unfold w
  simp only [Units.val_mk0]
  rw [← Complex.exp_conj, ← Complex.exp_sub, ← Complex.exp_int_mul, ← Complex.exp_pi_mul_I]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
  field_simp
  ring

theorem aux : type_of% @OMA.S_mo_343377_c2.main := by
  intro p q hp hq
  refine ⟨fun k => ⟨?_, fun z z' => ?_, fun z => ?_⟩, fun k z A B C D => ?_, fun k i hi g hg => ?_,
    fun k l => ⟨fun φ hφ => shift_mem p q k l φ hφ, ?_, ?_⟩, fun k l hkl => ?_⟩
  · simp [h, w]
  · simp [h, w_mul, fromBlocks_multiply, smul_smul, mul_zpow, mul_comm]
  · have h1 := zpow_ne_zero (k + 1) (w_ne z)
    have h2 := zpow_ne_zero k (w_ne z)
    have s1 : star (w z ^ (k + 1)) = (w z ^ (k + 1))⁻¹ := by rw [star_zpow₀, w_star, inv_zpow]
    have s2 : star (w z ^ k) = (w z ^ k)⁻¹ := by rw [star_zpow₀, w_star, inv_zpow]
    change (h p q k z)ᴴ * J p q * h p q k z = J p q
    simp only [h, J, fromBlocks_conjTranspose, conjTranspose_smul, s1, s2, conjTranspose_one,
      conjTranspose_zero, fromBlocks_multiply]
    simp [smul_smul, h1, h2]
  · have h0 := w_ne z
    have h2 := zpow_ne_zero k h0
    have e : (starRingEnd ℂ) (z : ℂ) / (z : ℂ) = (w z)⁻¹ := by simp [w]
    rw [h_inv, e]
    change _ = fromBlocks A (w z • B) _ D
    simp only [h, fromBlocks_multiply, zpow_add_one₀ h0]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    congr 1
    · rw [inv_mul_cancel₀ (mul_ne_zero h2 h0), one_smul]
    · congr 1; field_simp
    · congr 1; field_simp
    · rw [inv_mul_cancel₀ h2, one_smul]
  · have hw : w i = -1 := by simp [w, hi]
    have e1 : h p q k i = (-(-1 : ℂ) ^ k) • J p q := by
      simp [h, J, hw, fromBlocks_smul, zpow_add_one₀, fromBlocks_neg]
    have c : (-(-1 : ℂ) ^ k) ≠ 0 := neg_ne_zero.2 (zpow_ne_zero _ (by norm_num))
    have ji : (J p q)⁻¹ = J p q := Matrix.inv_eq_right_inv (J_sq p q)
    have e2 : (h p q k i)⁻¹ = (-(-1 : ℂ) ^ k)⁻¹ • J p q := by
      apply Matrix.inv_eq_right_inv
      rw [e1, smul_mul_smul_comm, J_sq, mul_inv_cancel₀ c, one_smul]
    rw [e2, e1]
    symm
    apply Matrix.inv_eq_right_inv
    have hg' : gᴴ * J p q * g = J p q := hg
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [inv_mul_cancel₀ c, one_smul, ← mul_assoc, ← mul_assoc, hg', J_sq]
  · intro φ _ ψ _ he
    funext z
    have := congrFun he z
    exact smul_right_injective _ (zpow_ne_zero (l - k) (w_ne z)) this
  · intro ψ hψ
    refine ⟨_, shift_mem p q l k ψ hψ, ?_⟩
    funext z
    simp only [smul_smul, ← zpow_add₀ (w_ne z)]
    simp
  · rw [Set.disjoint_left]
    rintro φ ⟨g, hg, h1⟩ ⟨g', hg', h2⟩
    have hn : ((p + q) * (k - l) : ℤ) ≠ 0 := mul_ne_zero (by omega) (by omega)
    obtain ⟨z, hz⟩ := exists_w _ hn
    have d : ∀ (g) (_ : g ∈ U p q) (m : ℤ), (g * h p q m z * g⁻¹).det = w z ^ ((p + q) * m + p : ℤ) := by
      intro g hg m
      rw [Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det _).2 (U_det p q g hg)), h_det]
    have h3 := d g hg k
    rw [← h1, h2, d g' hg' l] at h3
    have h4 : w z ^ ((p + q) * (k - l) : ℤ) = 1 := by
      have : ((p + q) * (k - l) : ℤ) = ((p + q) * k + p) - ((p + q) * l + p) := by ring
      rw [this, zpow_sub₀ (w_ne z), ← h3, div_self (zpow_ne_zero _ (w_ne z))]
    rw [h4] at hz
    norm_num at hz

end P343377

theorem OMA.solution : type_of% @OMA.S_mo_343377_c2.main := P343377.aux
