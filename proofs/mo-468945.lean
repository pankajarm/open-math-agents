import OMAStatements.S_mo_468945
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_468945

lemma x214c_push4 (s t : Finset ℤ) (f : ℤ → ℤ → ℤ → ℤ → ℤ → ℂ) :
    ∑ x ∈ s, ∑ a ∈ t, ∑ b ∈ t, ∑ c ∈ t, ∑ d ∈ t, f x a b c d =
    ∑ a ∈ t, ∑ b ∈ t, ∑ c ∈ t, ∑ d ∈ t, ∑ x ∈ s, f x a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]

lemma x214c_mem (n : ℕ) (x y : ℤ) (hx : x ∈ symIcc n) (hy : y ∈ symIcc n) :
    x + y ∈ symIcc (2 * n) := by
  simp only [symIcc, Finset.mem_Icc] at *
  push_cast
  omega

lemma x214c_neg (n : ℕ) (x : ℤ) (hx : x ∈ symIcc n) : -x ∈ symIcc n := by
  simp only [symIcc, Finset.mem_Icc] at *
  omega

lemma x214c_exp (x y : ℤ) (t : ℝ) :
    Complex.exp (Complex.I * ((x + y : ℤ) : ℂ) * t) =
      Complex.exp (Complex.I * x * t) * Complex.exp (Complex.I * y * t) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_468945.main := by
  intro a b n
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ t₃
    have lhs : polyA a n t₁ t₂ t₃ * polyB b n t₁ t₃ =
        ∑ k ∈ symIcc n, ∑ j₁ ∈ symIcc n, ∑ j₂ ∈ symIcc n, ∑ l₁ ∈ symIcc n, ∑ l₂ ∈ symIcc n,
          a j₁ k l₁ * b j₂ l₂ *
            (Complex.exp (Complex.I * ((j₁ + j₂ : ℤ) : ℂ) * t₁) *
              Complex.exp (Complex.I * k * t₂) *
              Complex.exp (Complex.I * ((l₁ + l₂ : ℤ) : ℂ) * t₃)) := by
      unfold polyA polyB
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun j₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j₂ _ => ?_)
      refine Finset.sum_congr rfl (fun l₁ _ => ?_)
      refine Finset.sum_congr rfl (fun l₂ _ => ?_)
      rw [x214c_exp, x214c_exp]
      ring
    rw [lhs]
    unfold coeffC
    simp only [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    symm
    have : ∀ J ∈ symIcc (2 * n), (∑ L ∈ symIcc (2 * n), ∑ j₁ ∈ symIcc n, ∑ j₂ ∈ symIcc n,
        ∑ l₁ ∈ symIcc n, ∑ l₂ ∈ symIcc n,
        (if j₁ + j₂ = J ∧ l₁ + l₂ = L then a j₁ k l₁ * b j₂ l₂ else 0) *
          (Complex.exp (Complex.I * J * t₁) * Complex.exp (Complex.I * k * t₂) *
            Complex.exp (Complex.I * L * t₃))) =
        ∑ j₁ ∈ symIcc n, ∑ j₂ ∈ symIcc n, ∑ l₁ ∈ symIcc n, ∑ l₂ ∈ symIcc n,
        ∑ L ∈ symIcc (2 * n),
        (if j₁ + j₂ = J ∧ l₁ + l₂ = L then a j₁ k l₁ * b j₂ l₂ else 0) *
          (Complex.exp (Complex.I * J * t₁) * Complex.exp (Complex.I * k * t₂) *
            Complex.exp (Complex.I * L * t₃)) := fun J _ => x214c_push4 _ _ _
    rw [Finset.sum_congr rfl this, x214c_push4]
    refine Finset.sum_congr rfl (fun j₁ hj₁ => ?_)
    refine Finset.sum_congr rfl (fun j₂ hj₂ => ?_)
    refine Finset.sum_congr rfl (fun l₁ hl₁ => ?_)
    refine Finset.sum_congr rfl (fun l₂ hl₂ => ?_)
    simp only [ite_mul, zero_mul, ite_and]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq, if_pos (x214c_mem n _ _ hj₁ hj₂), Finset.sum_ite_eq,
      if_pos (x214c_mem n _ _ hl₁ hl₂)]
  · intro J k
    unfold coeffC
    refine Finset.sum_congr rfl (fun j₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l₁ hl₁ => ?_)
    have : ∀ j₂ ∈ symIcc n, (∑ l₂ ∈ symIcc n,
        if j₁ + j₂ = J ∧ l₁ + l₂ = 0 then a j₁ k l₁ * b j₂ l₂ else 0) =
        if J - j₁ = j₂ then a j₁ k l₁ * b j₂ (-l₁) else 0 := by
      intro j₂ _
      have e : ∀ l₂ : ℤ, (j₁ + j₂ = J ∧ l₁ + l₂ = 0) ↔ (J - j₁ = j₂ ∧ -l₁ = l₂) := by
        intro l₂; omega
      simp only [e, ite_and]
      rw [Finset.sum_ite_irrel, Finset.sum_ite_eq, if_pos (x214c_neg n _ hl₁),
        Finset.sum_const_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
