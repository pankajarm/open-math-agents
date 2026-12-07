import OMAStatements.S_mo_424147
import Mathlib

namespace OMA.W244

open TensorProduct

abbrev R := OMA.S_mo_424147.LaurentRing 4 1

noncomputable abbrev X : R := AddMonoidAlgebra.single (fun _ => (1:ℤ)) (1 : ZMod 4)

noncomputable abbrev I2 : Ideal R := Ideal.map (algebraMap (ZMod 4) R) (Ideal.span {(2 : ZMod 4)})

abbrev Q := R ⧸ I2

lemma mem_I2 (a : R) : a ∈ I2 ↔ ∃ c : R, a = 2 * c := by
  rw [I2, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, map_ofNat]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩; exact ⟨c, hc⟩

noncomputable def g : (R × Q) →ₗ[R] Q :=
  (Submodule.mkQ I2) ∘ₗ (LinearMap.fst R R Q) + (X - 1) • (LinearMap.snd R R Q)

lemma g_apply (p : R × Q) : g p = Submodule.mkQ I2 p.1 + (X - 1) • p.2 := rfl

noncomputable def e2 : LinearMap.ker g := ⟨(-(X - 1), Submodule.mkQ I2 1), by
  rw [LinearMap.mem_ker, g_apply]
  dsimp only
  rw [← LinearMap.map_smul, smul_eq_mul, mul_one, map_neg, neg_add_cancel]⟩

lemma QF_Q : OMA.S_mo_424147.QuasiFree 4 1 Q :=
  ⟨ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}, inferInstance, inferInstance,
    ⟨(Algebra.TensorProduct.quotIdealMapEquivTensorQuot R (Ideal.span {(2 : ZMod 4)})).toLinearEquiv⟩⟩

lemma QF_B : OMA.S_mo_424147.QuasiFree 4 1 (R × Q) := by
  refine ⟨ZMod 4 × (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}), inferInstance, inferInstance, ⟨?_⟩⟩
  exact ((TensorProduct.AlgebraTensorModule.rid (ZMod 4) R R).symm.prodCongr
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R (Ideal.span {(2 : ZMod 4)})).toLinearEquiv).trans
    (TensorProduct.prodRight (ZMod 4) R R (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})).symm


/-- the invariant -/
def Inv (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  (∀ m : M, ∃ m' : M, m + m = X • m' - m') → ∀ m : M, m + m = 0

lemma Inv_of_equiv {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (h : Inv N) : Inv M := by
  intro H m
  have H' : ∀ n : N, ∃ n' : N, n + n = X • n' - n' := by
    intro n
    obtain ⟨m', hm'⟩ := H (e.symm n)
    refine ⟨e m', ?_⟩
    have := congrArg e hm'
    simpa using this
  have := h H' (e m)
  apply e.injective
  simpa using this

noncomputable def aug : R →ₐ[ZMod 4] ZMod 4 :=
  AddMonoidAlgebra.lift (ZMod 4) (ZMod 4) (Fin 1 → ℤ) 1

lemma aug_X : aug X = 1 := by
  simp [aug]

lemma Inv_tensor (M₀ : Type) [AddCommGroup M₀] [Module (ZMod 4) M₀] : Inv (R ⊗[ZMod 4] M₀) := by
  let ε : R ⊗[ZMod 4] M₀ →ₗ[ZMod 4] M₀ :=
    (TensorProduct.lid (ZMod 4) M₀).toLinearMap ∘ₗ TensorProduct.map aug.toLinearMap LinearMap.id
  have hε1 : ∀ m : M₀, ε ((1 : R) ⊗ₜ m) = m := by
    intro m; simp [ε]
  have hεX : ∀ t : R ⊗[ZMod 4] M₀, ε (X • t) = ε t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul r m => simp [ε, TensorProduct.smul_tmul', aug_X]
    | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb]
  intro H
  have h0 : ∀ m : M₀, m + m = 0 := by
    intro m
    obtain ⟨t', ht'⟩ := H ((1 : R) ⊗ₜ m)
    have := congrArg ε ht'
    rw [map_add, hε1, map_sub, hεX, sub_self] at this
    exact this
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => rw [← TensorProduct.tmul_add, h0, TensorProduct.tmul_zero]
  | add a b ha hb =>
    calc a + b + (a + b) = (a + a) + (b + b) := by abel
      _ = 0 := by rw [ha, hb, add_zero]

lemma Inv_QF (M : Type) [AddCommGroup M] [Module R M] (h : OMA.S_mo_424147.QuasiFree 4 1 M) :
    Inv M := by
  obtain ⟨M₀, i1, i2, ⟨e⟩⟩ := h
  exact Inv_of_equiv e (Inv_tensor M₀)

lemma X_ne : (2 : R) * (X - 1) ≠ 0 := by
  intro h
  have e : (2 : R) * (X - 1) = AddMonoidAlgebra.single (fun _ => (1:ℤ)) (2 : ZMod 4)
      - AddMonoidAlgebra.single 0 (2 : ZMod 4) := by
    rw [mul_sub, mul_one, show (2 : R) = AddMonoidAlgebra.single 0 (2 : ZMod 4) from rfl,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [e, sub_eq_zero] at h
  have := congrArg (fun r : R => r.coeff 0) h
  simp only [AddMonoidAlgebra.coeff_single] at this
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne] at this
  · exact absurd this (by decide)
  · intro h1; have := congrFun h1 0; simp at this

lemma not_QF_A : ¬ OMA.S_mo_424147.QuasiFree 4 1 (LinearMap.ker g) := by
  intro h
  have hI := Inv_QF _ h
  have : e2 + e2 = 0 := by
    refine hI ?_ e2
    rintro ⟨⟨α, β⟩, hab⟩
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective I2 β
    have hk : Submodule.mkQ I2 (α + (X - 1) * b) = 0 := by
      rw [LinearMap.mem_ker, g_apply] at hab
      rw [map_add, ← smul_eq_mul, LinearMap.map_smul]; exact hab
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_I2] at hk
    obtain ⟨c, hc⟩ := hk
    have h4 : (4 : R) = 0 := by
      have : (4 : ZMod 4) = 0 := rfl
      rw [show (4 : R) = algebraMap (ZMod 4) R 4 from (map_ofNat _ 4).symm, this, map_zero]
    refine ⟨⟨(-2 * b, 0), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, g_apply]
      simp only [smul_zero, add_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_I2]
      exact ⟨-b, by ring⟩
    · apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, Prod.ext_iff]
      refine ⟨?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        have hα : α = 2 * c - (X - 1) * b := by rw [← hc]; ring
        rw [hα]
        linear_combination c * h4
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_zero, sub_zero]
        rw [← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_I2]
        exact ⟨b, (two_mul b).symm⟩
  have h2 := congrArg (fun p : LinearMap.ker g => (p : R × Q).1) this
  simp only [e2, Submodule.coe_add, Prod.fst_add, ZeroMemClass.coe_zero, Prod.fst_zero] at h2
  apply X_ne
  linear_combination -h2

noncomputable def e1 : LinearMap.ker g := ⟨(2, 0), by
  rw [LinearMap.mem_ker, g_apply, smul_zero, add_zero, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, mem_I2]
  exact ⟨1, (mul_one 2).symm⟩⟩

noncomputable def φ : (R × R) →ₗ[R] LinearMap.ker g :=
  (LinearMap.fst R R R).smulRight e1 + (LinearMap.snd R R R).smulRight e2

lemma φ_surj : Function.Surjective φ := by
  rintro ⟨⟨α, β⟩, hab⟩
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective I2 β
  have hk : Submodule.mkQ I2 (α + (X - 1) * b) = 0 := by
    rw [LinearMap.mem_ker, g_apply] at hab
    rw [map_add, ← smul_eq_mul, LinearMap.map_smul]; exact hab
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_I2] at hk
  obtain ⟨c, hc⟩ := hk
  refine ⟨(c, b), ?_⟩
  apply Subtype.ext
  simp only [φ, e1, e2, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Submodule.coe_add, Submodule.coe_smul, Prod.ext_iff]
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination -hc
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
    rw [← LinearMap.map_smul, smul_eq_mul, mul_one]

instance finK : Module.Finite R (LinearMap.ker g) := Module.Finite.of_surjective φ φ_surj

end OMA.W244

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424147.main) := by
  intro H
  have := (H 4 1 (by norm_num) (LinearMap.ker OMA.W244.g) (OMA.W244.R × OMA.W244.Q) OMA.W244.Q
    (LinearMap.ker OMA.W244.g).subtype OMA.W244.g (Submodule.subtype_injective _) ?_
    (Submodule.range_subtype _) OMA.W244.QF_Q).2 OMA.W244.QF_B
  · exact OMA.W244.not_QF_A this
  · intro q
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective OMA.W244.I2 q
    exact ⟨(a, 0), by simp [OMA.W244.g_apply]⟩
