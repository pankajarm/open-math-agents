import OMAStatements.S_mo_295778
import Mathlib

namespace OMA.W3010.mo295778

open Polynomial OMA.S_mo_295778

lemma deriv_facts (f g : ℂ[X]) (a : ℂ) (hf : (X - C a) * g = f) :
    derivative f = g + (X - C a) * derivative g ∧
    derivative (derivative f) = 2 * derivative g + (X - C a) * derivative (derivative g) := by
  subst hf
  constructor
  · simp [derivative_mul]
  · simp [derivative_mul]
    ring

theorem aux :
    ∀ {n : ℕ}, 0 < n → ∀ (p : ℂ[X]), p.Monic →
    p.natDegree = n + 1 → p.coeff n = 0 →
    ∀ (q h : Fin n → ℂ),
    (∀ i, p.derivative.eval (q i) = 0) →
    (∀ i, p.derivative.derivative.eval (q i) ≠ 0) →
    Function.Injective (fun i => p.eval (q i)) →
    (∀ i, h i ^ 2 = (p.derivative.derivative.eval (q i))⁻¹) →
    (∀ j, (canonicalDirection p (q j)).natDegree < n ∧
      ∀ i, (canonicalDirection p (q j)).eval (q i) = if i = j then 1 else 0) ∧
    ∀ i j, deformationMatrix p q h i j = if i = j then 0 else
      (p.eval (q j) - p.eval (q i)) * (h i * h j) / (q i - q j) ^ 2 := by
  intro n hn p _hmon hdeg _hcoeff q h hcrit hnd hinj hh
  have qinj : ∀ i j, q i = q j → i = j := by
    intro i j hij
    apply hinj
    simp only [hij]
  -- the quotient of the derivative by the linear factor at q j
  have hfac : ∀ j, (X - C (q j)) * (p.derivative /ₘ (X - C (q j))) = p.derivative := by
    intro j
    exact mul_divByMonic_eq_iff_isRoot.mpr (hcrit j)
  have hdegf : p.derivative.natDegree ≤ n := by
    have := natDegree_derivative_le p
    omega
  have hdegg : ∀ j, (p.derivative /ₘ (X - C (q j))).natDegree < n := by
    intro j
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    omega
  have hvanish : ∀ i j, i ≠ j → (p.derivative /ₘ (X - C (q j))).eval (q i) = 0 := by
    intro i j hij
    have h1 := congrArg (eval (q i)) (hfac j)
    rw [eval_mul, hcrit i] at h1
    simp only [eval_sub, eval_X, eval_C] at h1
    have hne : q i - q j ≠ 0 := sub_ne_zero.mpr (fun e => hij (qinj i j e))
    exact (mul_eq_zero.mp h1).resolve_left hne
  have hdiag : ∀ j, (p.derivative /ₘ (X - C (q j))).eval (q j) =
      p.derivative.derivative.eval (q j) := by
    intro j
    have h1 := (deriv_facts _ _ _ (hfac j)).1
    rw [h1]
    simp
  refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
  · unfold canonicalDirection
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (hdegg j)
  · intro i
    unfold canonicalDirection
    rw [eval_mul, eval_C]
    split_ifs with hij
    · subst hij
      rw [hdiag i]
      exact inv_mul_cancel₀ (hnd i)
    · rw [hvanish i j hij, mul_zero]
  · intro i j
    unfold deformationMatrix
    split_ifs with hij
    · rfl
    · have hgi : (p.derivative /ₘ (X - C (q j))).eval (q i) = 0 := hvanish i j hij
      obtain ⟨h1, h2⟩ := deriv_facts _ _ _ (hfac j)
      have e1 := congrArg (eval (q i)) h1
      have e2 := congrArg (eval (q i)) h2
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_ofNat] at e1 e2
      rw [hgi, zero_add] at e1
      have hd : q i - q j ≠ 0 := sub_ne_zero.mpr (fun e => hij (qinj i j e))
      have hF1 : p.derivative.derivative.eval (q i) ≠ 0 := hnd i
      have hcj : p.derivative.derivative.eval (q j) ≠ 0 := hnd j
      have hhj : h j ≠ 0 := by
        intro h0
        have := hh j
        rw [h0] at this
        simp at this
        exact hcj this.symm
      have hhj2 : (p.derivative.derivative.eval (q j))⁻¹ = h j ^ 2 := (hh j).symm
      unfold frameVariation hessianVariation canonicalDirection
      simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
      rw [hhj2, e1, e2]
      rw [e1] at hF1
      generalize eval (q i) (derivative (p.derivative /ₘ (X - C (q j)))) = a at hF1 ⊢
      generalize eval (q i) (derivative (derivative (p.derivative /ₘ (X - C (q j))))) = b
      have ha : a ≠ 0 := by
        intro h0
        apply hF1
        rw [h0, mul_zero]
      field_simp
      ring

end OMA.W3010.mo295778

theorem OMA.solution : type_of% @OMA.S_mo_295778.main := OMA.W3010.mo295778.aux
