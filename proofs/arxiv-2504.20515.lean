import OMAStatements.S_arxiv_2504_20515
import Mathlib

namespace OMA.W206

open Matrix

theorem dotD {n : ℕ} {u v : ℝ → Fin n → ℝ} {u' v' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivWithinAt (fun x => u x i) (u' i) s t)
    (hv : ∀ i, HasDerivWithinAt (fun x => v x i) (v' i) s t) :
    HasDerivWithinAt (fun x => u x ⬝ᵥ v x) (u' ⬝ᵥ v t + u t ⬝ᵥ v') s t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (hu i).mul (hv i))
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact h

theorem mulVecD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {u : ℝ → Fin n → ℝ} {u' : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivWithinAt (fun x => u x i) (u' i) s t) :
    ∀ i, HasDerivWithinAt (fun x => (A *ᵥ u x) i) ((A *ᵥ u') i) s t := by
  intro i
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun j _ => (hu j).const_mul (A i j))
  simp only [mulVec, dotProduct]
  exact h

theorem skew0 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  linarith

end OMA.W206

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_20515.main := by
  intro n m hm A hA q p I hI hq hp qdot pdot t u ht hu
  have hderiv : ∀ s ∈ I, HasDerivWithinAt
      (fun r => OMA.S_arxiv_2504_20515.firstIntegral m A (q r) (p r)) 0 I s := by
    intro s hs
    have hq' : ∀ i, HasDerivWithinAt (fun r => q r i) ((m⁻¹ • p s) i) I s := by
      intro i; simpa using qdot s hs i
    have hp' : ∀ i, HasDerivWithinAt (fun r => p r i)
        ((A *ᵥ p s + OMA.S_arxiv_2504_20515.multiplier m A (q s) (p s) • q s) i) I s := by
      intro i; simpa using pdot s hs i
    have hAp := OMA.W206.mulVecD A hp'
    have hAq := OMA.W206.mulVecD A hq'
    have hnu := (OMA.W206.dotD hp' hAq).sub ((OMA.W206.dotD hp' hp').const_mul m⁻¹)
    have hF := (OMA.W206.dotD hAp hAp).sub (hnu.pow 2)
    unfold OMA.S_arxiv_2504_20515.firstIntegral
    unfold OMA.S_arxiv_2504_20515.multiplier at hF ⊢
    refine hF.congr_deriv ?_
    have s1 := OMA.W206.skew0 A hA (p s)
    have s2 := OMA.W206.skew0 A hA (q s)
    have s3 := OMA.W206.skew0 A hA (A *ᵥ p s)
    have hpq : p s ⬝ᵥ q s = 0 := hp s hs
    simp only [Pi.sub_apply, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (q s) (p s), dotProduct_comm (A *ᵥ p s) (p s),
      dotProduct_comm (A *ᵥ q s) (A *ᵥ p s), dotProduct_comm (q s) (A *ᵥ q s),
      dotProduct_comm (A *ᵥ (A *ᵥ p s)) (A *ᵥ p s)]
    have s2' : A *ᵥ q s ⬝ᵥ q s = 0 := by rw [dotProduct_comm]; exact s2
    simp only [s1, s2', s3, hpq]
    ring
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hderiv
    (fun _ _ => by simp) hI ht hu
  simp at key
  exact (sub_eq_zero.mp key).symm
