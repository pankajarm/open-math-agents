import OMAStatements.S_mo_133947_c2
import Mathlib

namespace OMA.W1_mo_133947_c2

open Matrix

open OMA.S_mo_133947_c2

variable {K : Type} [Field K] {m : ℕ}

lemma bil_symm (A : Matrix (Fin m) (Fin m) K) (hA : A.IsSymm) (x y : Fin m → K) :
    bil A x y = bil A y x := by
  unfold bil
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

lemma bil_add_left (A : Matrix (Fin m) (Fin m) K) (x y z : Fin m → K) :
    bil A (x + y) z = bil A x z + bil A y z := by
  simp [bil, add_dotProduct]

lemma bil_sub_left (A : Matrix (Fin m) (Fin m) K) (x y z : Fin m → K) :
    bil A (x - y) z = bil A x z - bil A y z := by
  simp [bil, sub_dotProduct]

lemma bil_smul_left (A : Matrix (Fin m) (Fin m) K) (a : K) (x z : Fin m → K) :
    bil A (a • x) z = a * bil A x z := by
  simp [bil, smul_dotProduct]

lemma bil_sub_right (A : Matrix (Fin m) (Fin m) K) (x y z : Fin m → K) :
    bil A x (y - z) = bil A x y - bil A x z := by
  simp [bil, Matrix.mulVec_sub, dotProduct_sub]

lemma bil_smul_right (A : Matrix (Fin m) (Fin m) K) (a : K) (x z : Fin m → K) :
    bil A x (a • z) = a * bil A x z := by
  simp [bil, Matrix.mulVec_smul, dotProduct_smul]

lemma quad_comb (A : Matrix (Fin m) (Fin m) K) (hA : A.IsSymm) (a b : K) (h p : Fin m → K) :
    quad A (a • h - b • p) =
      a ^ 2 * quad A h - 2 * a * b * bil A h p + b ^ 2 * quad A p := by
  unfold quad
  simp only [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right]
  rw [bil_symm A hA p h]
  ring

lemma bil_stereo (A : Matrix (Fin m) (Fin m) K) (p h : Fin m → K) (hp : quad A p = 0) :
    bil A (stereo A p h) p = 2 * bil A h p ^ 2 := by
  unfold stereo
  rw [bil_sub_left, bil_smul_left, bil_smul_left]
  unfold quad at hp
  rw [hp]; ring

lemma quad_stereo (A : Matrix (Fin m) (Fin m) K) (hA : A.IsSymm) (p h : Fin m → K)
    (hp : quad A p = 0) : quad A (stereo A p h) = 0 := by
  unfold stereo
  rw [quad_comb A hA, hp]; ring

/-- Move `w` into the hyperplane `c ⬝ᵥ h = 0` along `p`. -/
lemma proj_facts (A : Matrix (Fin m) (Fin m) K) (hA : A.IsSymm) (p c w : Fin m → K)
    (hp : quad A p = 0) (hcp : c ⬝ᵥ p ≠ 0) :
    let μ := (c ⬝ᵥ w) / (c ⬝ᵥ p)
    c ⬝ᵥ (w - μ • p) = 0 ∧ bil A (w - μ • p) p = bil A w p ∧
      quad A (w - μ • p) = quad A w - 2 * μ * bil A w p := by
  intro μ
  refine ⟨?_, ?_, ?_⟩
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [μ]; field_simp; ring
  · rw [bil_sub_left, bil_smul_left]
    unfold quad at hp; rw [hp]; ring
  · have := quad_comb A hA 1 μ w p
    rw [one_smul] at this
    rw [this, hp]; ring


end OMA.W1_mo_133947_c2

open OMA.S_mo_133947_c2 OMA.W1_mo_133947_c2 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_133947_c2.main := by
  intro K _ h2 n A hA hdet p c hp hcp
  refine ⟨fun h => ⟨quad_stereo A hA p h hp, bil_stereo A p h hp⟩, ?_, ?_, ?_⟩
  · have hAp : A *ᵥ p ≠ 0 := by
      intro h0
      have hp0 : p = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
      rw [hp0, dotProduct_zero] at hcp
      exact hcp rfl
    obtain ⟨i, hi⟩ : ∃ i, (A *ᵥ p) i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hAp (funext hcon)
    have hb : bil A (Pi.single i 1) p ≠ 0 := by
      simpa [bil] using hi
    refine ⟨stereo A p (Pi.single i 1), quad_stereo A hA p _ hp, ?_⟩
    rw [bil_stereo A p _ hp]
    exact mul_ne_zero h2 (pow_ne_zero 2 hb)
  · intro w hw hwp
    obtain ⟨h1, h2', h3⟩ := proj_facts A hA p c w hp hcp
    refine ⟨_, h1, by rw [h2']; exact hwp, 2 * bil A w p, mul_ne_zero h2 hwp, ?_⟩
    unfold stereo
    rw [h2', h3, hw]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro h h' hc hc' hb hb' t ht
    unfold stereo at ht
    have hq : quad A h = t * quad A h' := by
      have := congrArg (fun v => c ⬝ᵥ v) ht
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hc, hc', mul_zero,
        zero_sub] at this
      have h3 : (quad A h - t * quad A h') * (c ⬝ᵥ p) = 0 := by linear_combination (-1 : K) * this
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linear_combination h4
      · exact absurd h4 hcp
    rw [hq, smul_sub, smul_smul, smul_smul, sub_left_inj] at ht
    have hB : (2 * bil A h p) ≠ 0 := mul_ne_zero h2 hb
    refine ⟨(t * (2 * bil A h' p)) / (2 * bil A h p), ?_, ?_⟩
    · intro h0
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · rw [h0, zero_smul] at ht
        have : h = 0 := (smul_eq_zero.mp ht).resolve_left hB
        apply hb; rw [this]; simp [bil]
      · exact hB h0
    · have := congrArg (fun v => (2 * bil A h p)⁻¹ • v) ht
      simp only [smul_smul, inv_mul_cancel₀ hB, one_smul] at this
      rw [div_eq_inv_mul]
      exact this

