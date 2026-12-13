import OMAStatements.S_mo_270375
import Mathlib
-- Credit: @pankajarm
open Matrix

namespace OMA.X213w7_270375
open OMA.S_mo_270375

def Ug {n : ℕ} (g : (Fin n → ℂ) → (Fin n → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => g (Pi.single j 1) i

theorem col_eq {n : ℕ} (g : (Fin n → ℂ) → (Fin n → ℂ)) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : ∀ v, g v = V *ᵥ star v) : V = Ug g := by
  ext i j
  have := congrFun (hV (Pi.single j 1)) i
  simp only [Ug, Matrix.of_apply, this]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem rep {n : ℕ} (g : (Fin n → ℂ) → (Fin n → ℂ))
    (hadd : ∀ u v, g (u + v) = g u + g v)
    (hsm : ∀ (c : ℂ) v, g (c • v) = star c • g v) (v : Fin n → ℂ) :
    g v = Ug g *ᵥ star v := by
  let G : (Fin n → ℂ) →+ (Fin n → ℂ) := AddMonoidHom.mk' g hadd
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : g v = ∑ j, star (v j) • g (Pi.single j 1) := by
    conv_lhs => rw [hv]
    have := map_sum G (fun j => v j • (Pi.single j (1 : ℂ) : Fin n → ℂ)) Finset.univ
    simp only [G, AddMonoidHom.mk'_apply] at this
    rw [this]
    simp only [hsm]
  rw [h1]
  funext i
  simp [Finset.sum_apply, Matrix.mulVec, dotProduct, Ug, mul_comm]

theorem unitary1 {n : ℕ} (g : (Fin n → ℂ) → (Fin n → ℂ))
    (hinner : ∀ u v, hermInner (g u) (g v) = hermInner v u) :
    (Ug g)ᴴ * Ug g = 1 := by
  ext i j
  have := hinner (Pi.single i 1) (Pi.single j 1)
  simp only [hermInner] at this
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Ug, Matrix.of_apply]
  rw [this]
  simp [Pi.single_apply, Matrix.one_apply]

theorem part_a : ∀ (n : ℕ) (g : (Fin n → ℂ) → (Fin n → ℂ)),
      (∀ u v, g (u + v) = g u + g v) →
      (∀ (c : ℂ) v, g (c • v) = star c • g v) →
      (∀ u v, hermInner (g u) (g v) = hermInner v u) →
      (∃! U : Matrix (Fin n) (Fin n) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ v, g v = U *ᵥ (star v)) := by
  intro n g hadd hsm hinner
  have h1 := unitary1 g hinner
  refine ⟨Ug g, ⟨h1, mul_eq_one_comm.1 h1, rep g hadd hsm⟩, ?_⟩
  rintro V ⟨_, _, hV⟩
  exact col_eq g V hV

theorem part_b : ∀ (n : ℕ) (g : (Fin n → ℂ) → (Fin n → ℂ)),
      (∀ u v, g (u + v) = g u + g v) →
      (∀ (c : ℂ) v, g (c • v) = star c • g v) →
      (∀ u v, hermInner (g u) (g v) = hermInner v u) →
      ((∀ v, g (g v) = -v) →
        (∀ v, hermInner v (g v) = 0) ∧
        (∀ U : Matrix (Fin n) (Fin n) ℂ, (∀ v, g v = U *ᵥ (star v)) → Uᵀ = -U) ∧
        Even n) := by
  intro n g hadd hsm hinner hgg
  have h1 := unitary1 g hinner
  -- antisymmetry of U
  have hanti : (Ug g)ᵀ = -(Ug g) := by
    -- U * conj U = -1
    have hUU : Ug g * (Ug g).map star = -1 := by
      ext i j
      have := congrFun (hgg (Pi.single j 1)) i
      rw [rep g hadd hsm (g (Pi.single j 1))] at this
      rw [Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply] at this
      simp only [Matrix.map_apply]
      have e : ∀ k, g (Pi.single j 1) k = Ug g k j := fun k => rfl
      simp only [e] at this
      rw [this]
      simp [Pi.single_apply, Matrix.one_apply]
    have hconj : (Ug g).map star = -(Ug g)ᴴ := by
      have := congrArg (fun M => (Ug g)ᴴ * M) hUU
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at this
      exact this
    ext i j
    have := congrFun (congrFun hconj j) i
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] at this
    have := congrArg star this
    simp only [star_star, star_neg] at this
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    exact this
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have := hinner (g v) v
    rw [hgg] at this
    have hneg : hermInner (-v) (g v) = -hermInner v (g v) := by
      simp [hermInner, Finset.sum_neg_distrib]
    rw [hneg] at this
    have h2 : (2 : ℂ) * hermInner v (g v) = 0 := by linear_combination -this
    simpa using h2
  · intro U hU
    rw [col_eq g U hU]
    exact hanti
  · have hdet : (Ug g).det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det h1
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    have := congrArg Matrix.det hanti
    rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at this
    have h3 : ((-1 : ℂ) ^ n) = 1 := by
      have h4 : (1 - (-1 : ℂ) ^ n) * (Ug g).det = 0 := by linear_combination this
      rcases mul_eq_zero.1 h4 with h | h
      · linear_combination -h
      · exact absurd h hdet
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h3

theorem solution' : ∀ (n : ℕ) (g : (Fin n → ℂ) → (Fin n → ℂ)),
      (∀ u v, g (u + v) = g u + g v) →
      (∀ (c : ℂ) v, g (c • v) = star c • g v) →
      (∀ u v, hermInner (g u) (g v) = hermInner v u) →
      (∃! U : Matrix (Fin n) (Fin n) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ v, g v = U *ᵥ (star v)) ∧
      ((∀ v, g (g v) = -v) →
        (∀ v, hermInner v (g v) = 0) ∧
        (∀ U : Matrix (Fin n) (Fin n) ℂ, (∀ v, g v = U *ᵥ (star v)) → Uᵀ = -U) ∧
        Even n) :=
  fun n g h1 h2 h3 => ⟨part_a n g h1 h2 h3, part_b n g h1 h2 h3⟩

end OMA.X213w7_270375

theorem OMA.solution : type_of% @OMA.S_mo_270375.main := OMA.X213w7_270375.solution'
