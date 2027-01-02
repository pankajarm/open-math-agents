import OMAStatements.S_mo_370003_c2
import Mathlib

namespace P370003

open TensorProduct OMA.S_mo_370003_c2

variable {G : Type} [Group G] {σ : G → G → Circle}

lemma lam_apply (g x : G) (ξ : G → ℂ) : lam σ g ξ x = (σ g (g⁻¹ * x) : ℂ) * ξ (g⁻¹ * x) := rfl

lemma gen_mul (h : IsCocycle σ) (g k : G) : gen σ g * gen σ k = (σ g k : ℂ) • gen σ (g * k) := by
  apply Subtype.ext
  refine LinearMap.ext fun ξ => funext fun x => ?_
  change (σ g (g⁻¹ * x) : ℂ) * ((σ k (k⁻¹ * (g⁻¹ * x)) : ℂ) * ξ (k⁻¹ * (g⁻¹ * x))) =
    (σ g k : ℂ) * ((σ (g * k) ((g * k)⁻¹ * x) : ℂ) * ξ ((g * k)⁻¹ * x))
  have e : (g * k)⁻¹ * x = k⁻¹ * (g⁻¹ * x) := by group
  have := h.assoc g k (k⁻¹ * (g⁻¹ * x))
  rw [mul_inv_cancel_left] at this
  have h2 := congrArg (fun z : Circle => (z : ℂ)) this
  simp only [Circle.coe_mul] at h2
  rw [e]
  generalize ξ (k⁻¹ * (g⁻¹ * x)) = t
  linear_combination (-t) * h2

lemma gen_one (h : IsCocycle σ) : gen σ 1 = 1 := by
  apply Subtype.ext
  refine LinearMap.ext fun ξ => funext fun x => ?_
  change (σ 1 (1⁻¹ * x) : ℂ) * ξ (1⁻¹ * x) = ξ x
  simp [h.left_one]

/-- the coefficient of `λ_σ(g)` -/
noncomputable def coef (σ : G → G → Circle) (g : G) : L σ →ₗ[ℂ] ℂ := by
  classical
  exact (LinearMap.proj g).comp ((LinearMap.applyₗ (Pi.single 1 1 : G → ℂ)).comp (L σ).val.toLinearMap)

lemma coef_gen (h : IsCocycle σ) (g k : G) [Decidable (k = g)] : coef σ g (gen σ k) = if k = g then 1 else 0 := by
  classical
  change (σ k (k⁻¹ * g) : ℂ) * (Pi.single 1 1 : G → ℂ) (k⁻¹ * g) = _
  by_cases hk : k = g
  · subst hk; simp [h.right_one]
  · rw [if_neg hk, Pi.single_eq_of_ne (by rwa [Ne, inv_mul_eq_one]), mul_zero]

lemma coef_self (h : IsCocycle σ) (g : G) : coef σ g (gen σ g) = 1 := by
  classical rw [coef_gen h, if_pos rfl]

lemma scal [Finite G] (h : IsCocycle σ) (hG : HasGroupLike σ) : IsCoboundary σ := by
  obtain ⟨c, Δ, ε, hΔ, hε, -⟩ := hG
  have hc : ∀ g, c g ≠ 0 := by
    intro g h0
    have := hε (gen σ g)
    rw [hΔ, h0, zero_smul, map_zero] at this
    have h2 := congrArg (fun z => TensorProduct.lid ℂ ℂ ((coef σ g).lTensor ℂ z)) this
    simp [coef_self h] at h2
  have hm : ∀ g k, c (g * k) = c g * c k * (σ g k : ℂ) := by
    intro g k
    have h1 := map_mul Δ (gen σ g) (gen σ k)
    rw [gen_mul h, map_smul, hΔ, hΔ, hΔ, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, gen_mul h] at h1
    have h2 := congrArg (fun z => TensorProduct.lid ℂ ℂ (TensorProduct.map (coef σ (g * k)) (coef σ (g * k)) z)) h1
    simp only [map_smul, TensorProduct.map_tmul, coef_self h, TensorProduct.lid_tmul, smul_eq_mul, mul_one] at h2
    have h0 : (σ g k : ℂ) ≠ 0 := Circle.coe_ne_zero _
    apply mul_left_cancel₀ h0
    rw [h2]; ring
  have hn : ∀ g, ‖c g‖ = 1 := by
    let N : G →* ℝ := 
      { toFun := fun g => ‖c g‖
        map_one' := by
          have := hm 1 1
          rw [h.left_one, mul_one] at this
          have h3 : c 1 * (c 1 - 1) = 0 := by
            simp at this; linear_combination -this
          rcases mul_eq_zero.1 h3 with h4 | h4
          · exact absurd h4 (hc 1)
          · rw [sub_eq_zero.1 h4, norm_one]
        map_mul' := fun g k => by rw [hm, norm_mul, norm_mul, Circle.norm_coe, mul_one] }
    intro g
    have h1 : N g ^ Nat.card G = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Nat.card_pos.ne').1 h1
  refine ⟨fun g => (⟨c g, mem_sphere_zero_iff_norm.2 (hn g)⟩ : Circle)⁻¹, fun g k => ?_⟩
  apply Circle.ext
  rw [Circle.coe_div, Circle.coe_mul]
  change (σ g k : ℂ) = (c g)⁻¹ * (c k)⁻¹ / (c (g * k))⁻¹
  rw [hm]
  have := hc g
  have := hc k
  field_simp

lemma iso [Finite G] (h : IsCocycle σ) (b : G → Circle) (hb : ∀ g k, σ g k = b g * b k / b (g * k)) :
    ∃ φ : MonoidAlgebra ℂ G ≃ₐ[ℂ] L σ, ∀ g, φ (MonoidAlgebra.of ℂ G g) = ((b g)⁻¹ : Circle) • gen σ g := by
  classical
  have hb1 : b 1 = 1 := by
    have := hb 1 1
    rw [h.left_one, mul_one] at this
    simpa using this.symm
  let u : G →* L σ :=
    { toFun := fun g => (((b g)⁻¹ : Circle) : ℂ) • gen σ g
      map_one' := by rw [hb1, gen_one h]; simp
      map_mul' := fun g k => by
        rw [smul_mul_smul_comm, gen_mul h, smul_smul, hb g k]
        congr 1
        rw [← Circle.coe_mul, ← Circle.coe_mul]
        congr 1
        rw [div_eq_mul_inv]
        rw [mul_comm ((b g)⁻¹ * (b k)⁻¹), mul_assoc, mul_comm (b (g * k))⁻¹, ← mul_assoc]
        rw [← mul_inv, mul_inv_cancel, one_mul] }
  let φ := MonoidAlgebra.lift ℂ (L σ) G u
  have hφ : ∀ g, φ (MonoidAlgebra.of ℂ G g) = (((b g)⁻¹ : Circle) : ℂ) • gen σ g := fun g => by
    simp [φ, u]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have key : ∀ (a : MonoidAlgebra ℂ G) (g : G), coef σ g (φ a) = (((b g)⁻¹ : Circle) : ℂ) * a.coeff g := by
      intro a g
      induction a using MonoidAlgebra.induction_on with
      | of k =>
        rw [hφ, map_smul, coef_gen h]
        by_cases hk : k = g
        · subst hk; simp
        · simp [hk]
      | add x y hx hy => rw [map_add, map_add, hx, hy]; simp [mul_add]
      | smul r x hx => rw [map_smul, map_smul, hx]; simp [mul_left_comm]
    ext g
    have := key a g
    rw [ha, map_zero] at this
    rcases mul_eq_zero.1 this.symm with h1 | h1
    · exact absurd h1 (Circle.coe_ne_zero _)
    · simpa using h1
  have hsurj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    have : ∀ x ∈ L σ, ∃ a, ((φ a : L σ) : Module.End ℂ (G → ℂ)) = x := by
      have h1 : L σ ≤ ((L σ).val.comp φ).range := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨g, rfl⟩
        refine ⟨(b g : ℂ) • MonoidAlgebra.of ℂ G g, ?_⟩
        change ((φ ((b g : ℂ) • MonoidAlgebra.of ℂ G g) : L σ) : Module.End ℂ (G → ℂ)) = lam σ g
        rw [map_smul, hφ, smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
        rfl
      intro x hx
      obtain ⟨a, ha⟩ := h1 hx
      exact ⟨a, ha⟩
    obtain ⟨a, ha⟩ := this x hx
    exact ⟨a, Subtype.ext ha⟩
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun g => hφ g⟩

lemma back [Finite G] (h : IsCocycle σ) (hG : IsCoboundary σ) : HasGroupLike σ := by
  obtain ⟨b, hb⟩ := hG
  obtain ⟨φ, hφ⟩ := iso h b hb
  let D : MonoidAlgebra ℂ G →ₐ[ℂ] L σ ⊗[ℂ] L σ := MonoidAlgebra.lift ℂ _ G
    { toFun := fun g => φ (MonoidAlgebra.of ℂ G g) ⊗ₜ φ (MonoidAlgebra.of ℂ G g)
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := fun g k => by rw [map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul] }
  let E : MonoidAlgebra ℂ G →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ _ G 1
  have hD : ∀ g, D (MonoidAlgebra.of ℂ G g) = φ (MonoidAlgebra.of ℂ G g) ⊗ₜ φ (MonoidAlgebra.of ℂ G g) := fun g => by
    simp [D]
  have hE : ∀ g, E (MonoidAlgebra.of ℂ G g) = 1 := fun g => by simp [E]
  have hs : ∀ g, φ.symm (gen σ g) = (b g : ℂ) • MonoidAlgebra.of ℂ G g := by
    intro g
    rw [AlgEquiv.symm_apply_eq, map_smul, hφ]
    change _ = (b g : ℂ) • ((((b g)⁻¹ : Circle) : ℂ) • gen σ g)
    rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
  refine ⟨fun g => (((b g)⁻¹ : Circle) : ℂ), ((D.comp φ.symm.toAlgHom : L σ →ₐ[ℂ] _) : L σ →ₙₐ[ℂ] _),
    (E.comp φ.symm.toAlgHom).toLinearMap, ?_, ?_, ?_⟩
  · intro g
    change D (φ.symm (gen σ g)) = _
    rw [hs, map_smul, hD, hφ]
    change (b g : ℂ) • (((((b g)⁻¹ : Circle) : ℂ) • gen σ g) ⊗ₜ[ℂ] ((((b g)⁻¹ : Circle) : ℂ) • gen σ g)) = _
    rw [TensorProduct.smul_tmul_smul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul]
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  · intro a
    obtain ⟨x, rfl⟩ := φ.surjective a
    change ((E.comp φ.symm.toAlgHom).toLinearMap).rTensor (L σ) (D (φ.symm (φ x))) = _
    rw [φ.symm_apply_apply]
    induction x using MonoidAlgebra.induction_on with
    | of k =>
      rw [hD, LinearMap.rTensor_tmul]
      change E (φ.symm (φ _)) ⊗ₜ _ = _
      rw [φ.symm_apply_apply, hE]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, TensorProduct.tmul_add]
    | smul r x hx => rw [map_smul, map_smul, hx, map_smul, TensorProduct.tmul_smul]
  · intro a
    obtain ⟨x, rfl⟩ := φ.surjective a
    change ((E.comp φ.symm.toAlgHom).toLinearMap).lTensor (L σ) (D (φ.symm (φ x))) = _
    rw [φ.symm_apply_apply]
    induction x using MonoidAlgebra.induction_on with
    | of k =>
      rw [hD, LinearMap.lTensor_tmul]
      change _ ⊗ₜ E (φ.symm (φ _)) = _
      rw [φ.symm_apply_apply, hE]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, TensorProduct.add_tmul]
    | smul r x hx => rw [map_smul, map_smul, hx, map_smul, TensorProduct.smul_tmul']

/-- the Pauli cocycle -/
noncomputable def pauli (g h : Multiplicative (ZMod 2 × ZMod 2)) : Circle :=
  if g.toAdd.2 * h.toAdd.1 = 0 then 1 else -1

lemma pauli_cocycle : IsCocycle pauli where
  assoc := by
    have key : ∀ g h k : Multiplicative (ZMod 2 × ZMod 2),
        ((if g.toAdd.2 * h.toAdd.1 = 0 then 1 else -1 : ℤˣ) * (if (g * h).toAdd.2 * k.toAdd.1 = 0 then 1 else -1 : ℤˣ)) =
        ((if h.toAdd.2 * k.toAdd.1 = 0 then 1 else -1 : ℤˣ) * (if g.toAdd.2 * (h * k).toAdd.1 = 0 then 1 else -1 : ℤˣ)) := by
      decide +kernel
    intro g h k
    have := key g h k
    unfold pauli
    split_ifs at this ⊢ <;> first | rfl | (exfalso; revert this; decide) | simp
  right_one := by intro g; simp [pauli]
  left_one := by intro g; simp [pauli]

end P370003

open P370003 OMA.S_mo_370003_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_370003_c2.main := by
  refine ⟨fun G _ _ σ h => ⟨⟨scal h, back h⟩, ?_⟩, pauli, pauli_cocycle, fun hG => ?_⟩
  · rintro ⟨b, hb⟩
    obtain ⟨φ, hφ⟩ := iso h b hb
    exact ⟨φ, fun g => (b g)⁻¹, hφ⟩
  · obtain ⟨b, hb⟩ := scal pauli_cocycle hG
    have h1 := hb (.ofAdd (1, 0)) (.ofAdd (0, 1))
    have h2 := hb (.ofAdd (0, 1)) (.ofAdd (1, 0))
    rw [mul_comm (b _), mul_comm (Multiplicative.ofAdd _), ← h2] at h1
    have h3 := congrArg (fun z : Circle => (z : ℂ)) h1
    simp [pauli] at h3
    norm_num at h3
