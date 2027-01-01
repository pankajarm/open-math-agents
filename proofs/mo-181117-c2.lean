import OMAStatements.S_mo_181117_c2
import Mathlib

open scoped TensorProduct
open OMA.S_mo_181117_c2

namespace P181117

variable {A : Type} [CStarAlgebra A] {r : ℕ} {n : Fin r → ℕ} (b : Module.Basis (Idx n) ℂ A)

lemma tau_unit (hb : IsMatrixBasis b) (τ : A →ₗ[ℂ] ℂ) (ht : IsFaithfulTrace τ) (i : Fin r) (k l : Fin (n i)) (h : k ≠ l) :
    τ (b ⟨i, k, l⟩) = 0 := by
  have h1 : b ⟨i, k, k⟩ * b ⟨i, k, l⟩ = b ⟨i, k, l⟩ := by rw [hb.1, if_pos rfl]
  rw [← h1, ht.1, hb.1, if_neg h.symm, map_zero]

lemma orth (hb : IsMatrixBasis b) (τ : A →ₗ[ℂ] ℂ) (ht : IsFaithfulTrace τ) (α β : Idx n) (h : α ≠ β) :
    τ (b α * star (b β)) = 0 := by
  obtain ⟨i, k, l⟩ := α
  obtain ⟨j, m, t⟩ := β
  rw [hb.2.2]
  by_cases hij : i = j
  · subst hij
    rw [hb.1]
    split_ifs with hl
    · refine tau_unit b hb τ ht i k m fun hk => h ?_
      rw [hk, hl]
    · exact map_zero _
  · rw [hb.2.1 _ _ _ _ hij, map_zero]

lemma w_ne (τ : A →ₗ[ℂ] ℂ) (ht : IsFaithfulTrace τ) (α : Idx n) : τ (b α * star (b α)) ≠ 0 :=
  fun h => b.ne_zero α (ht.2 _ h)

lemma fourier_repr (hb : IsMatrixBasis b) (τ : A →ₗ[ℂ] ℂ) (ht : IsFaithfulTrace τ) (s : ℂ) (x : A) (γ : Idx n) :
    fourierTr τ s x (star (b γ)) = s * (b.repr x γ * τ (b γ * star (b γ))) := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [fourierTr, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Finset.sum_mul,
    map_sum, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single γ]
  · intro β _ hβ; rw [orth b hb τ ht β γ hβ, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma fourier_bij (hb : IsMatrixBasis b) (τ : A →ₗ[ℂ] ℂ) (ht : IsFaithfulTrace τ) (s : ℂ) (hs : s ≠ 0) :
    Function.Bijective (fourierTr τ s) := by
  haveI : FiniteDimensional ℂ A := b.finiteDimensional_of_finite
  let F : A →ₗ[ℂ] Module.Dual ℂ A :=
    { toFun := fourierTr τ s
      map_add' := fun x y => by ext z; simp [fourierTr, add_mul, mul_add]
      map_smul' := fun q x => by ext z; simp [fourierTr, mul_left_comm] }
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply b.repr.injective
    ext γ
    have h := fourier_repr b hb τ ht s x γ
    have h0 : fourierTr τ s x = 0 := hx
    rw [h0, LinearMap.zero_apply, eq_comm, mul_eq_zero, mul_eq_zero] at h
    simpa [hs, w_ne b τ ht γ] using h
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := A)).symm).1 hinj⟩

lemma pair_star (H : WeakHopf A) (hb : IsMatrixBasis b) (τ : A →ₗ[ℂ] ℂ) (ht : IsFaithfulTrace τ) (s : ℂ) (α β γ : Idx n) :
    dualMul H (fourierTr τ s (b α)) (fourierTr τ s (b β)) (star (b γ)) =
      star (c H b γ α β) * ((s * τ (b α * star (b α))) * (s * τ (b β * star (b β)))) := by
  classical
  have hF : ∀ α μ, fourierTr τ s (b α) (star (b μ)) = if α = μ then s * τ (b α * star (b α)) else 0 := by
    intro α μ
    rw [fourier_repr b hb τ ht, b.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring
  have hΔ : H.Δ (star (b γ)) = ∑ q : Idx n × Idx n, star ((b.tensorProduct b).repr (H.Δ (b γ)) q) •
      (star (b q.1) ⊗ₜ[ℂ] star (b q.2)) := by
    rw [H.comul_star]
    conv_lhs => rw [← (b.tensorProduct b).sum_repr (H.Δ (b γ))]
    rw [star_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_smul, Module.Basis.tensorProduct_apply, TensorProduct.star_tmul]
  simp only [dualMul, LinearMap.comp_apply, hΔ, map_sum, map_smul, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, smul_eq_mul, hF]
  rw [Finset.sum_eq_single (α, β)]
  · simp [c]
  · rintro ⟨μ, ν⟩ _ h
    by_cases h1 : α = μ
    · by_cases h2 : β = ν
      · exact absurd (by rw [h1, h2]) h
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma formula (H : WeakHopf A) (hb : IsMatrixBasis b) (τ : A →ₗ[ℂ] ℂ) (ht : IsFaithfulTrace τ) (s : ℂ) (hs : s ≠ 0)
    (α β γ : Idx n) : d H τ s b γ α β =
      s * (τ (b α * star (b α)) * τ (b β * star (b β)) / τ (b γ * star (b γ))) * star (c H b γ α β) := by
  have h1 : fourierTr τ s (conv H τ s (b α) (b β)) = dualMul H (fourierTr τ s (b α)) (fourierTr τ s (b β)) :=
    Function.invFun_eq ((fourier_bij b hb τ ht s hs).2 _)
  have h2 := fourier_repr b hb τ ht s (conv H τ s (b α) (b β)) γ
  rw [h1, pair_star b H hb τ ht] at h2
  have hw := w_ne b τ ht γ
  have h3 : d H τ s b γ α β * τ (b γ * star (b γ)) =
      s * (τ (b α * star (b α)) * τ (b β * star (b β))) * star (c H b γ α β) := by
    apply mul_left_cancel₀ hs
    rw [d, ← h2]; ring
  rw [← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff hw, h3]

end P181117

open P181117 in
theorem OMA.solution : type_of% @OMA.S_mo_181117_c2.main := by
  intro A _ H r n b hb τ ht s hs w δ
  have hf := formula b H hb τ ht s hs
  refine ⟨fourier_bij b hb τ ht s hs, hf, ?_, ?_⟩
  · intro h1 hsd α β γ
    have hw : ∀ α : Idx n, τ (b α * star (b α)) = 1 := by
      rintro ⟨i, k, l⟩
      rw [hb.2.2, hb.1, if_pos rfl, h1]
    rw [hf, hw, hw, hw, hsd]; simp
  · refine forall_congr' fun α => forall_congr' fun β => forall_congr' fun γ => ?_
    have hw := w_ne b τ ht γ
    rw [hf]
    constructor
    · intro h hc
      have h2 := mul_right_cancel₀ (star_ne_zero.2 hc) h
      rw [← mul_div_assoc, div_eq_iff hw] at h2
      exact h2
    · intro h
      by_cases hc : c H b γ α β = 0
      · rw [hc]; simp
      · rw [← mul_div_assoc, div_eq_iff hw |>.2 (h hc)]
