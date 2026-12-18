import OMAStatements.S_mo_281435

open OMA.S_mo_281435
open scoped TensorProduct

private lemma ratFunc_X_not_sq : ∀ r : RatFunc (ZMod 2), r ^ 2 ≠ RatFunc.X := by
  intro r hr2
  have hq : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hqC : (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective (ZMod 2))).mpr hq
  have heq : (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) (r.num ^ 2) =
      (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) (Polynomial.X * r.denom ^ 2) := by
    rw [map_pow, map_mul, map_pow, RatFunc.algebraMap_X]
    rw [← RatFunc.num_div_denom r, div_pow] at hr2
    exact (div_eq_iff (pow_ne_zero 2 hqC)).mp hr2
  have hpoly : r.num ^ 2 = Polynomial.X * r.denom ^ 2 :=
    RatFunc.algebraMap_injective (ZMod 2) heq
  have hp0 : r.num ≠ 0 := by
    intro hp
    rw [hp, zero_pow (by norm_num)] at hpoly
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq) hpoly.symm
  have hdeg_eq := congr_arg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg_eq
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281435.main) := by
  intro hmain
  let k := RatFunc (ZMod 2)
  let t : k := RatFunc.X
  have ht0 : t ≠ 0 := by
    intro h0
    have := congr_arg (fun _ => (0 : k)) h0
    have hX : (Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := Polynomial.X_ne_zero
    exact hX (RatFunc.algebraMap_injective (ZMod 2) (by simpa [t, RatFunc.algebraMap_X] using h0))
  let A := QuadraticAlgebra k t 0
  have hFrob : HasFrobeniusForm k A := by
    refine ⟨{ toFun := fun x => x.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, ?_⟩
    intro a ha
    have h1 := ha ⟨1, 0⟩
    have h2 := ha ⟨0, 1⟩
    simp [A] at h1 h2
    have him : a.im = 0 := h2.resolve_left ht0
    ext
    · exact h1
    · exact him
  have hunit : ∀ a : A, a ≠ 0 → IsUnit a := by
    intro a ha
    have hchar2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have hnorm_ne : a.re ^ 2 + t * a.im ^ 2 ≠ 0 := by
      intro h0
      by_cases him : a.im = 0
      · rw [him, zero_pow (by norm_num), mul_zero, add_zero] at h0
        have hre : a.re = 0 := eq_zero_of_pow_eq_zero h0
        exact ha (by ext <;> assumption)
      · have hsq : (a.re / a.im) ^ 2 = t := by
          rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]
          have : a.re ^ 2 = -(t * a.im ^ 2) := eq_neg_of_add_eq_zero_left h0
          have hneg : -(t * a.im ^ 2) = t * a.im ^ 2 := by
            have hadd : t * a.im ^ 2 + t * a.im ^ 2 = 0 := by
              rw [← two_mul, hchar2, zero_mul]
            exact (eq_neg_of_add_eq_zero_left hadd).symm
          rw [this, hneg]
        exact ratFunc_X_not_sq (a.re / a.im) hsq
    let inv_a : A := ⟨(a.re ^ 2 + t * a.im ^ 2)⁻¹ * a.re, (a.re ^ 2 + t * a.im ^ 2)⁻¹ * a.im⟩
    refine isUnit_iff_exists_inv.mpr ⟨inv_a, ?_⟩
    ext
    · simp [A, inv_a, QuadraticAlgebra.re_one]
      have hre : a.re * ((a.re ^ 2 + t * a.im ^ 2)⁻¹ * a.re) +
          t * a.im * ((a.re ^ 2 + t * a.im ^ 2)⁻¹ * a.im) =
          (a.re ^ 2 + t * a.im ^ 2)⁻¹ * (a.re ^ 2 + t * a.im ^ 2) := by ring
      rw [hre, inv_mul_cancel₀ hnorm_ne]
    · simp [A, inv_a, QuadraticAlgebra.im_one]
      have hadd : a.re * ((a.re ^ 2 + t * a.im ^ 2)⁻¹ * a.im) +
          a.im * ((a.re ^ 2 + t * a.im ^ 2)⁻¹ * a.re) =
          2 * (a.re * ((a.re ^ 2 + t * a.im ^ 2)⁻¹ * a.im)) := by ring
      rw [hadd, hchar2, zero_mul]
  have hjacA : (⊥ : Ideal A).jacobson = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    by_contra ha0
    rw [Ideal.mem_jacobson_iff] at ha
    obtain ⟨u, hu⟩ := hunit a ha0
    have hmem := ha (-↑u⁻¹)
    obtain ⟨v, hv⟩ := hmem
    have hzero : (1 + (-↑u⁻¹ : A) * a) = 0 := by
      rw [← hu, neg_mul, Units.inv_mul, add_neg_cancel]
    rw [Ideal.mem_bot] at hv
    have hv' : v * (1 + (-↑u⁻¹ : A) * a) = 1 := by linear_combination hv
    rw [hzero, mul_zero] at hv'
    exact zero_ne_one hv'
  have heq := hmain k A A hFrob hFrob
  rw [hjacA, Ideal.map_bot, Ideal.map_bot, bot_sup_eq] at heq
  let ω : A := ⟨0, 1⟩
  let z : A ⊗[k] A := ω ⊗ₜ[k] 1 - 1 ⊗ₜ[k] ω
  have hz_sq : z ^ 2 = 0 := by
    have hchar2 : (2 : A ⊗[k] A) = 0 := by
      have hk2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
      have := congr_arg (algebraMap k (A ⊗[k] A)) hk2
      simpa only [map_ofNat, map_zero] using this
    have hω2 : ω ^ 2 = algebraMap k A t := by
      ext <;> simp [A, ω, sq, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one]
    have h1 : z ^ 2 = (ω ^ 2) ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] (ω ^ 2) := by
      dsimp only [z]
      rw [sub_sq, hchar2, zero_mul, zero_mul, sub_zero,
        Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
    rw [h1, hω2, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← two_mul,
      hchar2, zero_mul]
  have hz_mem : z ∈ (⊥ : Ideal (A ⊗[k] A)).jacobson := by
    rw [Ideal.mem_jacobson_iff]
    intro y
    refine ⟨1 - y * z, Ideal.mem_bot.mpr ?_⟩
    linear_combination -y ^ 2 * hz_sq
  rw [heq, Ideal.mem_bot] at hz_mem
  let φ : A →ₗ[k] k :=
    { toFun := fun x => x.im, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ψ : A →ₗ[k] k :=
    { toFun := fun x => x.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hmap := congr_arg (TensorProduct.lift (LinearMap.lsmul k k |>.compl₂ ψ |>.comp φ)) hz_mem
  simp [z, φ, ψ, ω] at hmap
  exact one_ne_zero hmap
