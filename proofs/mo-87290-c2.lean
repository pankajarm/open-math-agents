import OMAStatements.S_mo_87290_c2
import Mathlib

namespace W87290

theorem nc {R : Type*} [Ring R] (a b₁ b₂ : R) (mu : Rˣ)
    (h2 : a * b₂ = mu * b₂ * a) (f₁ g₁ f₂ g₂ : R)
    (e1 : f₁ * a + g₁ * b₁ = 1) (e2 : f₂ * a + g₂ * b₂ = 1) :
    (f₂ + g₂ * f₁ * mu * b₂) * a + (g₂ * g₁) * (b₁ * b₂) = 1 := by
  have h : g₂ * (f₁ * a + g₁ * b₁) * b₂ = g₂ * b₂ := by rw [e1, mul_one]
  calc (f₂ + g₂ * f₁ * mu * b₂) * a + (g₂ * g₁) * (b₁ * b₂)
      = f₂ * a + (g₂ * f₁ * (mu * b₂ * a) + g₂ * g₁ * (b₁ * b₂)) := by noncomm_ring
    _ = f₂ * a + g₂ * (f₁ * a + g₁ * b₁) * b₂ := by rw [← h2]; noncomm_ring
    _ = 1 := by rw [h, e2]

end W87290

theorem OMA.solution : type_of% @OMA.S_mo_87290_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ a b₁ b₂ f₁ g₁ f₂ g₂ e1 e2
    have h : (f₁ * a + g₁ * b₁) * (f₂ * a + g₂ * b₂) = 1 := by rw [e1, e2, mul_one]
    have e1' : g₁ * b₁ = 1 - f₁ * a := by rw [← e1]; ring
    calc (f₁ + g₁ * f₂ * b₁) * a + (g₁ * g₂) * (b₁ * b₂)
        = f₁ * a + (g₁ * b₁) * (f₂ * a + g₂ * b₂) := by ring
      _ = 1 := by rw [e2, mul_one, e1']; ring
  · intro R _ a b₁ b₂ lam mu nu _ h2 _ f₁ g₁ f₂ g₂ e1 e2
    exact W87290.nc a b₁ b₂ mu h2 f₁ g₁ f₂ g₂ e1 e2
  · intro R _ a b₁ b₂ lam mu nu _ h2 _ s1 s2
    have m1 : (1 : R) ∈ Ideal.span {a, b₁} := by rw [s1]; trivial
    have m2 : (1 : R) ∈ Ideal.span {a, b₂} := by rw [s2]; trivial
    obtain ⟨f₁, g₁, e1⟩ := Submodule.mem_span_pair.mp m1
    obtain ⟨f₂, g₂, e2⟩ := Submodule.mem_span_pair.mp m2
    simp only [smul_eq_mul] at e1 e2
    rw [Ideal.eq_top_iff_one]
    refine Submodule.mem_span_pair.mpr ⟨f₂ + g₂ * f₁ * mu * b₂, g₂ * g₁, ?_⟩
    simp only [smul_eq_mul]
    exact W87290.nc a b₁ b₂ mu h2 f₁ g₁ f₂ g₂ e1 e2
