import OMAStatements.S_mo_145749

namespace OMA.S_mo_145749.Sol4

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

theorem p1a (H₁ H₂ : Type) [AddCommGroup H₁] [AddCommGroup H₂] (φ : H₁ →+ H₂)
    (h : Function.Bijective φ) :
    Function.Bijective (LinearMap.lTensor ℚ φ.toIntLinearMap) := by
  have h' : Function.Bijective φ.toIntLinearMap := h
  exact ((LinearEquiv.ofBijective φ.toIntLinearMap h').lTensor ℚ).bijective

theorem p1b (R : Type) [Ring R] (f g : R) (n : ℕ) (hn : 0 < n)
    (h1 : f * g = (n : R)) (h2 : g * f = (n : R)) :
    (((1 : ℚ) ⊗ₜ[ℤ] f) : ℚ ⊗[ℤ] R) * (((n : ℚ)⁻¹ ⊗ₜ[ℤ] g) : ℚ ⊗[ℤ] R) = 1 ∧
    (((n : ℚ)⁻¹ ⊗ₜ[ℤ] g) : ℚ ⊗[ℤ] R) * (((1 : ℚ) ⊗ₜ[ℤ] f) : ℚ ⊗[ℤ] R) = 1 := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ((n : ℚ)⁻¹ ⊗ₜ[ℤ] (n : R) : ℚ ⊗[ℤ] R) = 1 := by
    have : (n : R) = (n : ℤ) • (1 : R) := by simp
    rw [this, ← TensorProduct.smul_tmul]
    rw [Algebra.TensorProduct.one_def]
    congr 1
    rw [zsmul_eq_mul]
    push_cast
    field_simp
  constructor
  · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, h1, key]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, h2, key]

variable {B : Type u} [Category.{v} B] [Preadditive B]

theorem ker_to [HasKernels B] (P : B → Prop) (hK : ClosedUnderKernels P) :
    IdempotentComplete P := by
  intro X e hX he
  have hz : e ≫ (𝟙 X - e) = 0 := by
    rw [Preadditive.comp_sub, he, Category.comp_id, sub_self]
  refine ⟨kernel (𝟙 X - e), kernel.ι _, kernel.lift _ e hz, hK _ hX hX, ?_, kernel.lift_ι _ _ _⟩
  have hs : kernel.ι (𝟙 X - e) ≫ e = kernel.ι (𝟙 X - e) := by
    have := kernel.condition (𝟙 X - e)
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at this
    exact this.symm
  apply Mono.right_cancellation (f := kernel.ι (𝟙 X - e))
  rw [Category.assoc, kernel.lift_ι, hs, Category.id_comp]

theorem to_ker [HasKernels B] (hs : ∀ {X Y : B} (f : X ⟶ Y), IsSplitMono (kernel.ι f))
    (P : B → Prop) (hI : ClosedUnderIso P) (hC : IdempotentComplete P) :
    ClosedUnderKernels P := by
  intro X Y f hX _
  let ρ := retraction (kernel.ι f)
  have hρ : kernel.ι f ≫ ρ = 𝟙 _ := IsSplitMono.id (kernel.ι f)
  have he : (ρ ≫ kernel.ι f) ≫ (ρ ≫ kernel.ι f) = ρ ≫ kernel.ι f := by
    rw [Category.assoc, ← Category.assoc (kernel.ι f), hρ, Category.id_comp]
  obtain ⟨K, s, r, hK, h1, h2⟩ := hC (ρ ≫ kernel.ι f) hX he
  refine hI ⟨s ≫ ρ, kernel.ι f ≫ r, ?_, ?_⟩ hK
  · calc (s ≫ ρ) ≫ kernel.ι f ≫ r = s ≫ (ρ ≫ kernel.ι f) ≫ r := by simp only [Category.assoc]
      _ = s ≫ (r ≫ s) ≫ r := by rw [h2]
      _ = 𝟙 K := by simp only [Category.assoc]; rw [h1, ← Category.assoc, h1, Category.id_comp]
  · calc (kernel.ι f ≫ r) ≫ s ≫ ρ = kernel.ι f ≫ (r ≫ s) ≫ ρ := by simp only [Category.assoc]
      _ = kernel.ι f ≫ (ρ ≫ kernel.ι f) ≫ ρ := by rw [h2]
      _ = 𝟙 _ := by simp only [Category.assoc]; rw [hρ, ← Category.assoc, hρ, Category.id_comp]

theorem cok_to [HasCokernels B] (P : B → Prop) (hK : ClosedUnderCokernels P) :
    IdempotentComplete P := by
  intro X e hX he
  have hz : (𝟙 X - e) ≫ e = 0 := by
    rw [Preadditive.sub_comp, he, Category.id_comp, sub_self]
  refine ⟨cokernel (𝟙 X - e), cokernel.desc _ e hz, cokernel.π _, hK _ hX hX, ?_,
    cokernel.π_desc _ _ _⟩
  have hs : e ≫ cokernel.π (𝟙 X - e) = cokernel.π (𝟙 X - e) := by
    have := cokernel.condition (𝟙 X - e)
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at this
    exact this.symm
  apply Epi.left_cancellation (f := cokernel.π (𝟙 X - e))
  rw [← Category.assoc, cokernel.π_desc, hs, Category.comp_id]

theorem to_cok [HasCokernels B] (hs : ∀ {X Y : B} (f : X ⟶ Y), IsSplitEpi (cokernel.π f))
    (P : B → Prop) (hI : ClosedUnderIso P) (hC : IdempotentComplete P) :
    ClosedUnderCokernels P := by
  intro X Y f _ hY
  let σ := section_ (cokernel.π f)
  have hσ : σ ≫ cokernel.π f = 𝟙 _ := IsSplitEpi.id (cokernel.π f)
  have he : (cokernel.π f ≫ σ) ≫ (cokernel.π f ≫ σ) = cokernel.π f ≫ σ := by
    rw [Category.assoc, ← Category.assoc σ, hσ, Category.id_comp]
  obtain ⟨K, s, r, hK, h1, h2⟩ := hC (cokernel.π f ≫ σ) hY he
  refine hI ⟨s ≫ cokernel.π f, σ ≫ r, ?_, ?_⟩ hK
  · calc (s ≫ cokernel.π f) ≫ σ ≫ r = s ≫ (cokernel.π f ≫ σ) ≫ r := by
          simp only [Category.assoc]
      _ = s ≫ (r ≫ s) ≫ r := by rw [h2]
      _ = 𝟙 K := by simp only [Category.assoc]; rw [h1, ← Category.assoc, h1, Category.id_comp]
  · calc (σ ≫ r) ≫ s ≫ cokernel.π f = σ ≫ (r ≫ s) ≫ cokernel.π f := by
          simp only [Category.assoc]
      _ = σ ≫ (cokernel.π f ≫ σ) ≫ cokernel.π f := by rw [h2]
      _ = 𝟙 _ := by simp only [Category.assoc]; rw [hσ, ← Category.assoc, hσ, Category.id_comp]

end OMA.S_mo_145749.Sol4

open OMA.S_mo_145749.Sol4 in
theorem OMA.solution : type_of% @OMA.S_mo_145749.main := by
  refine ⟨p1a, p1b, ?_⟩
  intro B _ _ _ _ hk hc P hI
  exact ⟨⟨ker_to P, to_ker hk P hI⟩, ⟨cok_to P, to_cok hc P hI⟩⟩
