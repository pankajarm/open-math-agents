import OMAStatements.S_mo_138162_c2
import Mathlib

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_138162_c2.main := by
  intro n m A₀ A P _ ⟨x, hx⟩ G b xs
  let B : Matrix (Fin n × Fin n) (Fin m) ℝ := fun p i => (A i).vec p
  have hB (c : Fin m → ℝ) : B *ᵥ c = Matrix.vec (∑ i, c i • A i) := by
    funext p
    simp only [Matrix.mulVec, dotProduct, B, Matrix.vec_sum, Matrix.vec_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hG : G = Bᴴ * B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    change ((A i).transpose * A j).trace = (B.transpose * B) i j
    rw [← Matrix.vec_dotProduct_vec]
    rfl
  have hpsd : G.PosSemidef := by
    rw [hG]; exact Matrix.posSemidef_conjTranspose_mul_self B
  have hx' : ∑ i, x i • A i = P - A₀ := eq_sub_of_add_eq (by simpa only [add_comm] using hx)
  have hb : b = G *ᵥ x := by
    rw [hG, Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec, hB, hx']
    funext i
    change ((A i).transpose * (P - A₀)).trace = (B.transpose *ᵥ (P - A₀).vec) i
    rw [← Matrix.vec_dotProduct_vec]
    rfl
  have hlin (y : Fin m → ℝ) : A₀ + ∑ i, y i • A i = P ↔ ∑ i, y i • A i = ∑ i, x i • A i := by
    rw [hx']; constructor
    · intro h; exact eq_sub_of_add_eq (by simpa only [add_comm] using h)
    · intro h; rw [h]; abel
  have hsub (y z : Fin m → ℝ) : ∑ i, (y - z) i • A i = ∑ i, y i • A i - ∑ i, z i • A i := by
    simp [sub_smul, Finset.sum_sub_distrib]
  have hker (c : Fin m → ℝ) : G *ᵥ c = 0 ↔ ∑ i, c i • A i = 0 := by
    rw [hG, Matrix.conjTranspose_mul_self_mulVec_eq_zero, hB]
    constructor
    · intro h; exact Matrix.vec_inj.mp (h.trans (by ext; simp [Matrix.vec]))
    · intro h; rw [h]; ext; simp [Matrix.vec]
  have hgram (y : Fin m → ℝ) : A₀ + ∑ i, y i • A i = P ↔ G *ᵥ y = b := by
    rw [hlin, hb, ← sub_eq_zero, ← hsub, ← hker, Matrix.mulVec_sub, sub_eq_zero]
  have hherm : G.IsHermitian := hpsd.isHermitian
  have hfin : (spectrum ℝ G).Finite := by
    rw [hherm.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _
  have hGGG : G * cfc (fun t : ℝ => t⁻¹) G * G = G := by
    have h1 : G * cfc (fun t : ℝ => t⁻¹) G * G = cfc (fun t : ℝ => t * t⁻¹ * t) G := by
      rw [cfc_mul (fun t : ℝ => t * t⁻¹) (fun t => t) G (hfin.continuousOn _) (hfin.continuousOn _),
        cfc_mul (fun t : ℝ => t) (fun t => t⁻¹) G (hfin.continuousOn _) (hfin.continuousOn _)]
      rw [show (fun t : ℝ => t) = id from rfl, cfc_id ℝ G hherm.isSelfAdjoint]
    rw [h1]
    have h2 : (fun t : ℝ => t * t⁻¹ * t) = id := by
      funext t; by_cases ht : t = 0
      · simp [ht]
      · simp [ht]
    rw [h2, cfc_id ℝ G hherm.isSelfAdjoint]
  have hxs : G *ᵥ xs = b := by
    change G *ᵥ (cfc (fun t : ℝ => t⁻¹) G *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, hb, Matrix.mulVec_mulVec, hGGG]
  have hxs_sol : A₀ + ∑ i, xs i • A i = P := (hgram xs).mpr hxs
  have hdecomp (y : Fin m → ℝ) : A₀ + ∑ i, y i • A i = P ↔
      ∃ c : Fin m → ℝ, ∑ i, c i • A i = 0 ∧ y = xs + c := by
    rw [hgram]
    constructor
    · intro h
      refine ⟨y - xs, ?_, by abel⟩
      rw [← hker, Matrix.mulVec_sub, h, hxs, sub_self]
    · rintro ⟨c, hc, rfl⟩
      rw [Matrix.mulVec_add, hxs, (hker c).mpr hc, add_zero]
  have hinj (hA : LinearIndependent ℝ A) (c : Fin m → ℝ) (hc : ∑ i, c i • A i = 0) : c = 0 := by
    have := hA.fintypeLinearCombination_injective (show
      Fintype.linearCombination ℝ A c = Fintype.linearCombination ℝ A 0 by
        simp only [Fintype.linearCombination_apply, hc, Pi.zero_apply, zero_smul,
          Finset.sum_const_zero])
    exact this
  have huniq_iff : (∀ y z : Fin m → ℝ, A₀ + ∑ i, y i • A i = P →
          A₀ + ∑ i, z i • A i = P → y = z) ↔ LinearIndependent ℝ A := by
    constructor
    · intro h
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 := h (xs + c) xs ((hdecomp _).mpr ⟨c, hc, rfl⟩) hxs_sol
      have h2 : c = 0 := by simpa using h1
      intro i; rw [h2]; rfl
    · intro hA y z hy hz
      obtain ⟨c, hc, rfl⟩ := (hdecomp y).mp hy
      obtain ⟨d, hd, rfl⟩ := (hdecomp z).mp hz
      rw [hinj hA c hc, hinj hA d hd]
  have hmin : ∀ y : Fin m → ℝ, A₀ + ∑ i, y i • A i = P → xs ⬝ᵥ xs ≤ y ⬝ᵥ y := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := (hdecomp y).mp hy
    set H := cfc (fun t : ℝ => t⁻¹) G with hH
    have hHsa : IsSelfAdjoint H := IsSelfAdjoint.cfc
    have hHt : Hᵀ = H := by
      have := hHsa.star_eq
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hcomm : G * H = H * G := by
      have := cfc_commute_cfc (fun t : ℝ => t) (fun t : ℝ => t⁻¹) G
      rw [show (fun t : ℝ => t) = id from rfl, cfc_id ℝ G hherm.isSelfAdjoint] at this
      exact this.eq
    have hHGH : H * G * H = H := by
      have h1 : H * G * H = cfc (fun t : ℝ => t⁻¹ * t * t⁻¹) G := by
        rw [cfc_mul (fun t : ℝ => t⁻¹ * t) (fun t => t⁻¹) G (hfin.continuousOn _) (hfin.continuousOn _),
          cfc_mul (fun t : ℝ => t⁻¹) (fun t => t) G (hfin.continuousOn _) (hfin.continuousOn _)]
        rw [show (fun t : ℝ => t) = id from rfl, cfc_id ℝ G hherm.isSelfAdjoint]
      rw [h1]
      congr 1
      funext t; by_cases ht : t = 0
      · simp [ht]
      · field_simp
    have hGc : G *ᵥ c = 0 := (hker c).mpr hc
    have hHc : H *ᵥ c = 0 := by
      rw [← hHGH, mul_assoc, hcomm, ← mul_assoc, ← Matrix.mulVec_mulVec, hGc, Matrix.mulVec_zero]
    have horth : xs ⬝ᵥ c = 0 := by
      change (H *ᵥ b) ⬝ᵥ c = 0
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHt, hHc,
        zero_dotProduct]
    have hcc : 0 ≤ c ⬝ᵥ c := by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (c i))
    have : (xs + c) ⬝ᵥ (xs + c) = xs ⬝ᵥ xs + 2 * (xs ⬝ᵥ c) + c ⬝ᵥ c := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm c xs]; ring
    rw [this, horth]; linarith
  refine ⟨hpsd, hxs_sol, hgram, hdecomp, huniq_iff, hmin, ?_⟩
  intro hA
  have hpd : G.PosDef := by
    rw [hG]
    have hBinj : Function.Injective B.mulVec := by
      intro c d h
      rw [hB, hB] at h
      have : c - d = 0 := hinj hA _ (by rw [hsub, Matrix.vec_inj.mp h, sub_self])
      exact sub_eq_zero.mp this
    simpa only [Matrix.mul_one] using
      (Matrix.PosDef.one (n := Fin n × Fin n) (R := ℝ)).conjTranspose_mul_mul_same hBinj
  refine ⟨hpd, fun y hy => ?_⟩
  rw [← (hgram y).mp hy, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hpd.isUnit), Matrix.one_mulVec]
