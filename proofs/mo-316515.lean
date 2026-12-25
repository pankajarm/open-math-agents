import OMAStatements.S_mo_316515

namespace OMA.S_mo_316515.Sol3

open OMA.S_mo_316515

theorem first {ι κ : Type*} [Fintype ι] [Fintype κ] (F : κ → ι → ι → ℝ) (f : κ → κ → κ → ℝ)
    (hF : ∀ a μ ν, F a μ ν = -F a ν μ)
    (hf1 : ∀ a b d, f a b d = -f b a d) (hf2 : ∀ a b d, f a b d = -f a d b) :
    scalar (c F f) = -(1/4) * (∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2)
        + (1/4) * (∑ a, ∑ b, ∑ d, f a b d ^ 2) := by
  have hF0 : ∀ a μ, F a μ μ = 0 := fun a μ => by linarith [hF a μ μ]
  have g1 : ∀ a b, f a a b = 0 := fun a b => by linarith [hf1 a a b]
  have g2 : ∀ a b, f a b b = 0 := fun a b => by linarith [hf2 a b b]
  have g3 : ∀ a b, f a b a = 0 := fun a b => by linarith [hf1 a b a, hf2 b a a, g2 a a, hf2 a b a, g1 b a]
  simp only [scalar, Γ, Fintype.sum_sum_type, c, hF0, sub_zero, zero_sub, neg_zero, zero_div, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, neg_neg]
  have e1 : ∀ (x x1 : ι) (x2 : κ), (-(-F x2 x x1 / 2 * (-F x2 x x1 / 2)) - -F x2 x x1 * (F x2 x1 x / 2))
      = -(3/4) * F x2 x x1 ^ 2 := by
    intro x x1 x2; rw [hF x2 x1 x]; ring
  have e2 : ∀ (x : ι) (x1 : κ) (x2 : ι), -(-F x1 x2 x / 2 * (F x1 x2 x / 2)) = (1/4) * F x1 x2 x ^ 2 := by
    intro x x1 x2; ring
  have e3 : ∀ (x : κ) (x1 x2 : ι), -(F x x1 x2 / 2 * (-F x x1 x2 / 2)) = (1/4) * F x x1 x2 ^ 2 := by
    intro x x1 x2; ring
  have e4 : ∀ x x1 x2 : κ, ((f x1 x1 x2 - f x1 x2 x1 + f x2 x1 x1) / 2 * ((f x x2 x - f x2 x x + f x x x2) / 2) -
                  (f x x1 x2 - f x1 x2 x + f x2 x x1) / 2 * ((f x1 x2 x - f x2 x x1 + f x x1 x2) / 2) -
                f x x1 x2 * ((f x2 x1 x - f x1 x x2 + f x x2 x1) / 2)) = (1/4) * f x x1 x2 ^ 2 := by
    intro x x1 x2
    have c1 : f x1 x2 x = f x x1 x2 := by linarith [hf1 x1 x2 x, hf2 x2 x1 x, hf1 x2 x x1, hf2 x x2 x1]
    have c2 : f x2 x x1 = f x x1 x2 := by linarith [hf1 x2 x x1, hf2 x x2 x1]
    have c3 : f x2 x1 x = -f x x1 x2 := by linarith [hf1 x2 x1 x]
    have c4 : f x1 x x2 = -f x x1 x2 := hf1 x1 x x2
    have c5 : f x x2 x1 = -f x x1 x2 := hf2 x x2 x1
    rw [g1, g3, g2, g3, g2, g1, c1, c2, c3, c4, c5]; ring
  simp only [e1, e2, e3, e4, Finset.sum_add_distrib, ← Finset.mul_sum]
  have A : ∑ x : ι, ∑ x1 : ι, ∑ x2 : κ, F x2 x x1 ^ 2 = ∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2 := by
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  have B : ∑ x : ι, ∑ x1 : κ, ∑ x2 : ι, F x1 x2 x ^ 2 = ∑ a, ∑ μ, ∑ ν, F a μ ν ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  rw [A, B]; ring

theorem second {κ : Type*} [Fintype κ] (f : κ → κ → κ → ℝ) :
    (∑ a, ∑ b, ∑ d, f a b d ^ 2) = 0 ↔ ∀ a b d, f a b d = 0 := by
  constructor
  · intro h a b d
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun d _ => sq_nonneg (f a b d))).mp h a (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      Finset.sum_nonneg fun d _ => sq_nonneg (f a b d))).mp h1 b (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => sq_nonneg (f a b d))).mp h2 d (Finset.mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h3
  · intro h; simp [h]

end OMA.S_mo_316515.Sol3

open OMA.S_mo_316515.Sol3 in
theorem OMA.solution : type_of% @OMA.S_mo_316515.main := by
  intro ι κ _ _ F f hF hf1 hf2
  have h := first F f hF hf1 hf2
  refine ⟨h, ?_⟩
  rw [h, ← second f]
  constructor
  · intro e; linarith
  · intro e; rw [e]; ring
