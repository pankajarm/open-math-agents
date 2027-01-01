import OMAStatements.S_arxiv_2301_13351_c2
import Mathlib

namespace WF05Mixed

open Matrix

variable {n : Type} [Fintype n]

theorem nonneg_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · have h := hA.dotProduct_mulVec_pos hx
    simp only [star_trivial] at h
    exact h.le

theorem eq_zero_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) (x : n → ℝ)
    (h : x ⬝ᵥ (A *ᵥ x) = 0) : x = 0 := by
  by_contra hx
  have h' := hA.dotProduct_mulVec_pos hx
  simp only [star_trivial] at h'
  linarith

/-- The energy identity of the constraint `M q = G T`. -/
theorem energy (M G : Matrix n n ℝ) (T q : n → ℝ) (h : M *ᵥ q = G *ᵥ T) :
    T ⬝ᵥ (Gᵀ *ᵥ q) = q ⬝ᵥ (M *ᵥ q) := by
  rw [h, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, transpose_transpose]

/-- Testing the second equation against `T`. -/
theorem tested (M N G : Matrix n n ℝ) (Δt κ : ℝ) (T q f : n → ℝ) (h1 : M *ᵥ q = G *ᵥ T)
    (h2 : Δt⁻¹ • (N *ᵥ T) + κ • (Gᵀ *ᵥ q) = f) :
    Δt⁻¹ * (T ⬝ᵥ (N *ᵥ T)) + κ * (q ⬝ᵥ (M *ᵥ q)) = T ⬝ᵥ f := by
  rw [← h2, dotProduct_add, dotProduct_smul, dotProduct_smul, energy M G T q h1, smul_eq_mul,
    smul_eq_mul]

theorem unique_zero (M N G : Matrix n n ℝ) (Δt κ : ℝ) (hM : M.PosDef) (hN : N.PosDef)
    (hΔt : 0 < Δt) (hκ : 0 < κ) (T q : n → ℝ) (h1 : M *ᵥ q = G *ᵥ T)
    (h2 : Δt⁻¹ • (N *ᵥ T) + κ • (Gᵀ *ᵥ q) = 0) : T = 0 ∧ q = 0 := by
  have h := tested M N G Δt κ T q 0 h1 h2
  rw [dotProduct_zero] at h
  have a := nonneg_of_posDef hN T
  have b := nonneg_of_posDef hM q
  have hi : 0 < Δt⁻¹ := inv_pos.2 hΔt
  have a0 : T ⬝ᵥ (N *ᵥ T) = 0 := by nlinarith
  have b0 : q ⬝ᵥ (M *ᵥ q) = 0 := by nlinarith
  exact ⟨eq_zero_of_posDef hN T a0, eq_zero_of_posDef hM q b0⟩

/-- The block operator of the mixed system. -/
noncomputable def L (M N G : Matrix n n ℝ) (Δt κ : ℝ) :
    ((n → ℝ) × (n → ℝ)) →ₗ[ℝ] ((n → ℝ) × (n → ℝ)) :=
  LinearMap.prod
    (M.mulVecLin ∘ₗ LinearMap.snd ℝ _ _ - G.mulVecLin ∘ₗ LinearMap.fst ℝ _ _)
    (Δt⁻¹ • (N.mulVecLin ∘ₗ LinearMap.fst ℝ _ _) + κ • (Gᵀ.mulVecLin ∘ₗ LinearMap.snd ℝ _ _))

theorem L_apply (M N G : Matrix n n ℝ) (Δt κ : ℝ) (p : (n → ℝ) × (n → ℝ)) :
    L M N G Δt κ p = (M *ᵥ p.2 - G *ᵥ p.1, Δt⁻¹ • (N *ᵥ p.1) + κ • (Gᵀ *ᵥ p.2)) := by
  simp [L, mulVec_transpose]

theorem L_eq_iff (M N G : Matrix n n ℝ) (Δt κ : ℝ) (p : (n → ℝ) × (n → ℝ)) (f : n → ℝ) :
    L M N G Δt κ p = (0, f) ↔
      (M *ᵥ p.2 = G *ᵥ p.1 ∧ Δt⁻¹ • (N *ᵥ p.1) + κ • (Gᵀ *ᵥ p.2) = f) := by
  rw [L_apply, Prod.mk.injEq, sub_eq_zero]

theorem L_injective (M N G : Matrix n n ℝ) (Δt κ : ℝ) (hM : M.PosDef) (hN : N.PosDef)
    (hΔt : 0 < Δt) (hκ : 0 < κ) : Function.Injective (L M N G Δt κ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h := (L_eq_iff M N G Δt κ p 0).1 hp
  obtain ⟨hT, hq⟩ := unique_zero M N G Δt κ hM hN hΔt hκ p.1 p.2 h.1 h.2
  exact Prod.ext hT hq

theorem energy_decay (M N G : Matrix n n ℝ) (Δt κ : ℝ) (hM : M.PosDef) (hN : N.PosDef)
    (hΔt : 0 < Δt) (hκ : 0 < κ) (T T₀ q : n → ℝ) (h1 : M *ᵥ q = G *ᵥ T)
    (h2 : Δt⁻¹ • (N *ᵥ T) + κ • (Gᵀ *ᵥ q) = Δt⁻¹ • (N *ᵥ T₀)) :
    T ⬝ᵥ (N *ᵥ T) ≤ T₀ ⬝ᵥ (N *ᵥ T₀) := by
  have h := tested M N G Δt κ T q _ h1 h2
  rw [dotProduct_smul, smul_eq_mul] at h
  have b := nonneg_of_posDef hM q
  have hi : 0 < Δt⁻¹ := inv_pos.2 hΔt
  have hle : T ⬝ᵥ (N *ᵥ T) ≤ T ⬝ᵥ (N *ᵥ T₀) := by
    have : Δt⁻¹ * (T ⬝ᵥ (N *ᵥ T)) ≤ Δt⁻¹ * (T ⬝ᵥ (N *ᵥ T₀)) := by nlinarith
    exact le_of_mul_le_mul_left this hi
  have hsymm : Nᵀ = N := by
    have := hN.1
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hs : T₀ ⬝ᵥ (N *ᵥ T) = T ⬝ᵥ (N *ᵥ T₀) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]
  have hd := nonneg_of_posDef hN (T - T₀)
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct] at hd
  linarith

end WF05Mixed

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351_c2.main := by
  intro n _ M N G Δt κ hM hN hΔt hκ
  refine ⟨fun f => ?_, fun T T₀ q h1 h2 => WF05Mixed.energy_decay M N G Δt κ hM hN hΔt hκ T T₀ q h1 h2⟩
  have hinj := WF05Mixed.L_injective M N G Δt κ hM hN hΔt hκ
  have hsurj : Function.Surjective (WF05Mixed.L M N G Δt κ) :=
    LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨p, hp⟩ := hsurj (0, f)
  refine ⟨p, (WF05Mixed.L_eq_iff M N G Δt κ p f).1 hp, fun p' hp' => hinj ?_⟩
  rw [hp, (WF05Mixed.L_eq_iff M N G Δt κ p' f).2 hp']
