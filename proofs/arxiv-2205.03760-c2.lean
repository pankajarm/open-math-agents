import OMAStatements.S_arxiv_2205_03760_c2
import Mathlib

namespace W24h
open Matrix

variable {m n : ℕ}

lemma adj {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (v : Fin l → ℝ) (y : Fin k → ℝ) :
    v ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ v) ⬝ᵥ y := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

lemma self_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma reg_apply {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (γ : ℝ) (v : Fin l → ℝ) :
    (Mᵀ * M + γ • (1 : Matrix (Fin l) (Fin l) ℝ)) *ᵥ v = Mᵀ *ᵥ (M *ᵥ v) + γ • v := by
  rw [add_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec]

lemma reg_quad {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (γ : ℝ) (v : Fin l → ℝ) :
    v ⬝ᵥ ((Mᵀ * M + γ • (1 : Matrix (Fin l) (Fin l) ℝ)) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) + γ * (v ⬝ᵥ v) := by
  rw [reg_apply, dotProduct_add, adj, dotProduct_smul, smul_eq_mul]

lemma reg_unit {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (γ : ℝ) (hγ : 0 < γ) :
    IsUnit (Mᵀ * M + γ • (1 : Matrix (Fin l) (Fin l) ℝ)) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w h
  have h0 : (Mᵀ * M + γ • (1 : Matrix (Fin l) (Fin l) ℝ)) *ᵥ (v - w) = 0 := by
    rw [mulVec_sub]; exact sub_eq_zero.2 h
  have hq := reg_quad M γ (v - w)
  rw [h0, dotProduct_zero] at hq
  have h1 := self_nonneg (M *ᵥ (v - w))
  have h2 := self_nonneg (v - w)
  have h3 : (v - w) ⬝ᵥ (v - w) = 0 := by nlinarith
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)

theorem inner_min (S : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) (hγ : 0 < γ) (z : Fin m → ℝ) :
    IsLeast (Set.range fun u : Fin n → ℝ => (S *ᵥ u - z) ⬝ᵥ (S *ᵥ u - z) + γ * (u ⬝ᵥ u))
        (γ * (z ⬝ᵥ ((S * Sᵀ + γ • 1)⁻¹ *ᵥ z))) ∧
      ∀ u : Fin n → ℝ, (S *ᵥ u - z) ⬝ᵥ (S *ᵥ u - z) + γ * (u ⬝ᵥ u) = γ * (z ⬝ᵥ ((S * Sᵀ + γ • 1)⁻¹ *ᵥ z)) ↔
        u = (Sᵀ * S + γ • 1)⁻¹ *ᵥ (Sᵀ *ᵥ z) := by
  set A : Matrix (Fin n) (Fin n) ℝ := Sᵀ * S + γ • 1 with hA
  set B : Matrix (Fin m) (Fin m) ℝ := S * Sᵀ + γ • 1 with hB
  have hAu := reg_unit S γ hγ
  have hBu : IsUnit B := by
    have := reg_unit Sᵀ γ hγ
    rwa [transpose_transpose] at this
  have hBd := (isUnit_iff_isUnit_det B).1 hBu
  have hAd := (isUnit_iff_isUnit_det A).1 hAu
  set w := B⁻¹ *ᵥ z with hwdef
  have hw : B *ᵥ w = z := by rw [hwdef, mulVec_mulVec, mul_nonsing_inv _ hBd, one_mulVec]
  have hBw : B *ᵥ w = S *ᵥ (Sᵀ *ᵥ w) + γ • w := by
    have := reg_apply Sᵀ γ w
    rwa [transpose_transpose] at this
  have hu0 : A⁻¹ *ᵥ (Sᵀ *ᵥ z) = Sᵀ *ᵥ w := by
    have h1 : A *ᵥ (Sᵀ *ᵥ w) = Sᵀ *ᵥ z := by
      rw [hA, reg_apply, ← hw, hBw, mulVec_add, mulVec_smul]
    rw [← h1, mulVec_mulVec, nonsing_inv_mul _ hAd, one_mulVec]
  rw [hu0]
  set u0 := Sᵀ *ᵥ w with hu0def
  have hz : z = S *ᵥ u0 + γ • w := by rw [← hw, hBw]
  have key : ∀ u : Fin n → ℝ, (S *ᵥ u - z) ⬝ᵥ (S *ᵥ u - z) + γ * (u ⬝ᵥ u) =
      γ * (z ⬝ᵥ w) + ((S *ᵥ (u - u0)) ⬝ᵥ (S *ᵥ (u - u0)) + γ * ((u - u0) ⬝ᵥ (u - u0))) := by
    intro u
    set d := u - u0 with hd
    have hu : u = u0 + d := by rw [hd]; abel
    have e1 : S *ᵥ u - z = S *ᵥ d - γ • w := by rw [hu, hz, mulVec_add]; abel
    have e2 : (S *ᵥ d) ⬝ᵥ w = d ⬝ᵥ u0 := by rw [hu0def, adj]
    have e3 : (S *ᵥ u0) ⬝ᵥ w = u0 ⬝ᵥ u0 := by rw [hu0def, adj]
    rw [e1, hu, hz]
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [dotProduct_comm w (S *ᵥ d), e2, e3, dotProduct_comm d u0]
    ring
  have hnn : ∀ u : Fin n → ℝ, 0 ≤ (S *ᵥ (u - u0)) ⬝ᵥ (S *ᵥ (u - u0)) + γ * ((u - u0) ⬝ᵥ (u - u0)) :=
    fun u => add_nonneg (self_nonneg _) (mul_nonneg hγ.le (self_nonneg _))
  refine ⟨⟨⟨u0, ?_⟩, ?_⟩, fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only
    rw [key]; simp
  · rintro _ ⟨u, rfl⟩
    simp only
    rw [key]
    linarith [hnn u]
  · rw [key] at h
    have h1 := self_nonneg (S *ᵥ (u - u0))
    have h2 := self_nonneg (u - u0)
    have h3 : (u - u0) ⬝ᵥ (u - u0) = 0 := by nlinarith
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)
  · rw [h, key]; simp

end W24h

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_03760_c2.main :=
  fun _ _ S γ hγ z => W24h.inner_min S γ hγ z
