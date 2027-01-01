import OMAStatements.S_mo_443355_c2
import Mathlib

open scoped TensorProduct DirectSum
open OMA.S_mo_443355_c2

namespace P443355

variable {K G A : Type} [Field K] [AddCommGroup G] [DecidableEq G] [Ring A] [Algebra K A]
    (𝒜 : G → Submodule K A) [GradedAlgebra 𝒜] (t : G → G → Kˣ)

/-- Scaling of the component of degree `h` by `t g h`. -/
noncomputable def sg (g : G) : A →ₗ[K] A :=
  DirectSum.toModule K G A (fun h => (t g h : K) • (𝒜 h).subtype) ∘ₗ (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

lemma sg_apply (g h : G) (a : A) (ha : a ∈ 𝒜 h) : sg 𝒜 t g a = (t g h : K) • a := by
  simp only [sg, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem 𝒜 ha]
  erw [DirectSum.toModule_lof]
  simp

/-- Twisted left multiplication by the second factor. -/
noncomputable def rr : A →ₗ[K] Module.End K (A ⊗[K] A) :=
  DirectSum.toModule K G _ (fun g => (TensorProduct.mapBilinear (RingHom.id K) A A A A (sg 𝒜 t g)) ∘ₗ
    LinearMap.mul K A ∘ₗ (𝒜 g).subtype) ∘ₗ (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

lemma rr_apply (g h : G) (b a' b' : A) (hb : b ∈ 𝒜 g) (ha : a' ∈ 𝒜 h) :
    rr 𝒜 t b (a' ⊗ₜ b') = (t g h : K) • (a' ⊗ₜ (b * b')) := by
  simp only [rr, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply]
  rw [DirectSum.decompose_of_mem 𝒜 hb]
  erw [DirectSum.toModule_lof]
  simp [sg_apply 𝒜 t g h a' ha, TensorProduct.smul_tmul']

/-- The regular representation of the twisted tensor product on `A ⊗ A`. -/
noncomputable def Ph : A ⊗[K] A →ₗ[K] Module.End K (A ⊗[K] A) :=
  TensorProduct.lift ((LinearMap.mul K (Module.End K (A ⊗[K] A))).compl₁₂
    ((TensorProduct.mapBilinear (RingHom.id K) A A A A).flip LinearMap.id ∘ₗ LinearMap.mul K A) (rr 𝒜 t))

lemma Ph_apply (g h : G) (a b a' b' : A) (hb : b ∈ 𝒜 g) (ha : a' ∈ 𝒜 h) :
    Ph 𝒜 t (a ⊗ₜ b) (a' ⊗ₜ b') = (t g h : K) • ((a * a') ⊗ₜ (b * b')) := by
  simp only [Ph, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', Module.End.mul_apply,
    rr_apply 𝒜 t g h b a' b' hb ha, map_smul]
  simp

/-- Homogeneous tensors span. -/
lemma hind {P : A ⊗[K] A → Prop} (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hh : ∀ g h a b, a ∈ 𝒜 g → b ∈ 𝒜 h → P (a ⊗ₜ b)) (x : A ⊗[K] A) : P x := by
  induction x with
  | zero => exact h0
  | add x y hx hy => exact ha _ _ hx hy
  | tmul a b =>
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rwa [TensorProduct.zero_tmul]
    | add a a' h1 h2 => rw [TensorProduct.add_tmul]; exact ha _ _ h1 h2
    | homogeneous a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => rwa [TensorProduct.tmul_zero]
      | add a a' h1 h2 => rw [TensorProduct.tmul_add]; exact ha _ _ h1 h2
      | homogeneous b => exact hh _ _ _ _ a.2 b.2

variable {t} (ht : IsBicharacter t)

include ht in
lemma t_zero_right (g : G) : t g 0 = 1 := by
  have := ht.2 g 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

include ht in
lemma t_zero_left (g : G) : t 0 g = 1 := by
  have := ht.1 0 0 g
  rw [add_zero] at this
  exact left_eq_mul.1 this

include ht in
lemma Ph_one (x : A ⊗[K] A) : Ph 𝒜 t x (1 ⊗ₜ 1) = x := by
  induction x using hind 𝒜 with
  | h0 => simp
  | ha x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | hh g h a b ha hb =>
    rw [Ph_apply 𝒜 t h 0 a b 1 1 hb (SetLike.GradedOne.one_mem), t_zero_right ht]; simp

include ht in
lemma Ph_mul (g h : G) (a b a' b' : A) (hb : b ∈ 𝒜 g) (ha : a' ∈ 𝒜 h) :
    Ph 𝒜 t (a ⊗ₜ b) * Ph 𝒜 t (a' ⊗ₜ b') = (t g h : K) • Ph 𝒜 t ((a * a') ⊗ₜ (b * b')) := by
  induction b' using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add c c' h1 h2 => rw [TensorProduct.tmul_add, map_add, mul_add, h1, h2, mul_add, TensorProduct.tmul_add, map_add, smul_add]
  | @homogeneous k b' =>
    refine LinearMap.ext fun x => ?_
    induction x using hind 𝒜 with
    | h0 => simp
    | ha x y hx hy => rw [map_add, map_add, hx, hy]
    | hh i j c d hc hd =>
      rw [Module.End.mul_apply, Ph_apply 𝒜 t k i a' b' c d b'.2 hc, map_smul,
        Ph_apply 𝒜 t g (h + i) a b (a' * c) (b' * d) hb (SetLike.GradedMul.mul_mem ha hc),
        LinearMap.smul_apply, Ph_apply 𝒜 t (g + k) i (a * a') (b * b') c d (SetLike.GradedMul.mul_mem hb b'.2) hc,
        ht.1, ht.2, smul_smul, smul_smul, mul_assoc, mul_assoc]
      congr 1
      push_cast; ring

include ht in
lemma Ph_mem (x y : A ⊗[K] A) : ∃ z, Ph 𝒜 t z = Ph 𝒜 t x * Ph 𝒜 t y := by
  induction x using hind 𝒜 with
  | h0 => exact ⟨0, by simp⟩
  | ha x x' hx hx' =>
    obtain ⟨z, hz⟩ := hx
    obtain ⟨z', hz'⟩ := hx'
    exact ⟨z + z', by rw [map_add, hz, hz', map_add, add_mul]⟩
  | hh g h a b ha hb =>
    induction y using hind 𝒜 with
    | h0 => exact ⟨0, by simp⟩
    | ha x x' hx hx' =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨z', hz'⟩ := hx'
      exact ⟨z + z', by rw [map_add, hz, hz', map_add, mul_add]⟩
    | hh i j c d hc hd =>
      exact ⟨(t h i : K) • ((a * c) ⊗ₜ (b * d)), by rw [map_smul, Ph_mul 𝒜 ht h i a b c d hb hc]⟩

include ht in
lemma Ph_one' : Ph 𝒜 t (1 ⊗ₜ 1) = 1 := by
  refine LinearMap.ext fun x => ?_
  induction x using hind 𝒜 with
  | h0 => simp
  | ha x y hx hy => rw [map_add, map_add, hx, hy]
  | hh i j c d hc hd =>
    rw [Ph_apply 𝒜 t 0 i 1 1 c d SetLike.GradedOne.one_mem hc, t_zero_left ht]; simp

/-- The twisted tensor product, realised as an algebra of operators. -/
noncomputable def Tw : Subalgebra K (Module.End K (A ⊗[K] A)) :=
  { carrier := Set.range (Ph 𝒜 t)
    mul_mem' := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact Ph_mem 𝒜 ht x y
    add_mem' := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, map_add _ _ _⟩
    algebraMap_mem' := fun r => ⟨r • (1 ⊗ₜ 1), by
      rw [map_smul, Ph_one' 𝒜 ht, Algebra.algebraMap_eq_smul_one]⟩ }

noncomputable def eq : A ⊗[K] A ≃ₗ[K] Tw 𝒜 ht :=
  LinearEquiv.ofBijective ((Ph 𝒜 t).codRestrict (Subalgebra.toSubmodule (Tw 𝒜 ht)) (fun x => ⟨x, rfl⟩))
    ⟨fun x y hxy => by
      have h : Ph 𝒜 t x = Ph 𝒜 t y := congrArg Subtype.val hxy
      rw [← Ph_one 𝒜 ht x, h, Ph_one 𝒜 ht], fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

lemma eq_val (x) : ((eq 𝒜 ht x : Tw 𝒜 ht) : Module.End K (A ⊗[K] A)) = Ph 𝒜 t x := rfl

lemma eq_mul (g h : G) (a b a' b' : A) (hb : b ∈ 𝒜 g) (ha : a' ∈ 𝒜 h) :
    eq 𝒜 ht (a ⊗ₜ b) * eq 𝒜 ht (a' ⊗ₜ b') = (t g h : K) • eq 𝒜 ht ((a * a') ⊗ₜ (b * b')) :=
  Subtype.ext (Ph_mul 𝒜 ht g h a b a' b' hb ha)

lemma twisted : IsTwistedTensor (B := Tw 𝒜 ht) 𝒜 t (eq 𝒜 ht) :=
  ⟨Subtype.ext (Ph_one' 𝒜 ht), fun g h a b a' b' hb ha => eq_mul 𝒜 ht g h a b a' b' hb ha⟩

section form

variable (l : A →ₗ[K] K) (s : G) (χ : G → Kˣ)

/-- The form `l ⊗ l`. -/
noncomputable def ll : A ⊗[K] A →ₗ[K] K := (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map l l

lemma ll_tmul (a b : A) : ll l (a ⊗ₜ b) = l a * l b := by simp [ll]

variable (hs : ∀ g, g ≠ s → ∀ a ∈ 𝒜 g, l a = 0)

lemma ll_eq (g h : G) (a b a' b' : A) (hb : b ∈ 𝒜 g) (ha : a' ∈ 𝒜 h) :
    ll l ((eq 𝒜 ht).symm (eq 𝒜 ht (a ⊗ₜ b) * eq 𝒜 ht (a' ⊗ₜ b'))) = (t g h : K) * (l (a * a') * l (b * b')) := by
  rw [eq_mul 𝒜 ht g h a b a' b' hb ha, map_smul, LinearEquiv.symm_apply_apply, map_smul, ll_tmul, smul_eq_mul]

include hs in
lemma symm_form (hχ : ∀ g, ∀ a ∈ 𝒜 g, ∀ b, l (a * b) = χ g * l (b * a))
    (h1 : ∀ g, t s g = χ g) (h2 : ∀ g, t g s = (χ g)⁻¹) (x y : Tw 𝒜 ht) :
    ll l ((eq 𝒜 ht).symm (x * y)) = ll l ((eq 𝒜 ht).symm (y * x)) := by
  obtain ⟨x, rfl⟩ := (eq 𝒜 ht).surjective x
  obtain ⟨y, rfl⟩ := (eq 𝒜 ht).surjective y
  induction x using hind 𝒜 with
  | h0 => simp
  | ha x x' hx hx' => simp only [map_add, add_mul, mul_add, hx, hx']
  | hh g h a b ha hb =>
    induction y using hind 𝒜 with
    | h0 => simp
    | ha x x' hx hx' => simp only [map_add, add_mul, mul_add, hx, hx']
    | hh i j c d hc hd =>
      rw [ll_eq 𝒜 ht l h i a b c d hb hc, ll_eq 𝒜 ht l j g c d a b hd ha, hχ g a ha c, hχ h b hb d]
      by_cases e1 : i + g = s
      · by_cases e2 : j + h = s
        · have f1 : t h i * t h g = (χ h)⁻¹ := by rw [← ht.2, e1, h2]
          have f2 : t j g * t h g = χ g := by rw [← ht.1, e2, h1]
          have f3 : t h i * χ g * χ h = t j g := by
            rw [← f2, eq_comm, ← mul_inv_eq_iff_eq_mul, ← f1]
            calc t j g * (t h i * t h g) = t h i * (t j g * t h g) := by
                  rw [mul_left_comm]
              _ = _ := rfl
          rw [← f3]; push_cast; ring
        · rw [hs _ e2 _ (SetLike.GradedMul.mul_mem hd hb)]; ring
      · rw [hs _ e1 _ (SetLike.GradedMul.mul_mem hc ha)]; ring

include hs in
/-- Up to a unit, the twisted pairing with a homogeneous tensor is the ordinary one. -/
lemma untwist (h k : G) (a' b' : A) (ha : a' ∈ 𝒜 h) (hb : b' ∈ 𝒜 k) (x : A ⊗[K] A) :
    ll l ((eq 𝒜 ht).symm (eq 𝒜 ht x * eq 𝒜 ht (a' ⊗ₜ b'))) = (t (s - k) h : K) * ll l (x * (a' ⊗ₜ b')) := by
  induction x using hind 𝒜 with
  | h0 => simp
  | ha x x' hx hx' => simp only [map_add, add_mul, mul_add, hx, hx']
  | hh i j c d hc hd =>
    rw [ll_eq 𝒜 ht l j h c d a' b' hd ha, Algebra.TensorProduct.tmul_mul_tmul, ll_tmul]
    by_cases e : j + k = s
    · rw [← e, add_sub_cancel_right]
    · rw [hs _ e _ (SetLike.GradedMul.mul_mem hd hb)]; ring

/-- `l ⊗ l` is a Frobenius form for the ordinary tensor product. -/
lemma tensor_nondeg [FiniteDimensional K A] (hl : IsFrobeniusForm l) (x : A ⊗[K] A)
    (hx : ∀ a b : A, ll l (x * (a ⊗ₜ b)) = 0) : x = 0 := by
  classical
  let L : A →ₗ[K] Module.Dual K A := (LinearMap.mul K A).compr₂ l
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact hl a fun y => LinearMap.congr_fun ha y
  have hLs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := A)).symm).1 hL
  have hR : Function.Injective L.flip := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [← Module.forall_dual_apply_eq_zero_iff K a]
    intro φ
    obtain ⟨c, rfl⟩ := hLs φ
    exact LinearMap.congr_fun ha c
  have hRs : Function.Surjective L.flip := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := A)).symm).1 hR
  let b := Module.finBasis K A
  choose c hc using fun i => hRs (b.coord i)
  have hc' : ∀ i a, l (a * c i) = b.repr a i := fun i a => LinearMap.congr_fun (hc i) a
  apply (b.tensorProduct b).repr.injective
  ext ⟨i, j⟩
  have key : ∀ x, ll l (x * (c i ⊗ₜ c j)) = (b.tensorProduct b).repr x (i, j) := by
    intro x
    induction x with
    | zero => simp
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, Finsupp.add_apply]
    | tmul u v => rw [Algebra.TensorProduct.tmul_mul_tmul, ll_tmul, hc', hc']; simp [mul_comm]
  rw [← key, hx]; simp

include hs in
lemma nondeg [FiniteDimensional K A] (hl : IsFrobeniusForm l) :
    IsFrobeniusForm (B := Tw 𝒜 ht) (ll l ∘ₗ (eq 𝒜 ht).symm.toLinearMap) := by
  intro x hx
  obtain ⟨x, rfl⟩ := (eq 𝒜 ht).surjective x
  rw [tensor_nondeg l hl x ?_, map_zero]
  have : ∀ y : A ⊗[K] A, ll l (x * y) = 0 := by
    intro y
    induction y using hind 𝒜 with
    | h0 => simp
    | ha y y' h1 h2 => rw [mul_add, map_add, h1, h2, add_zero]
    | hh h k a b ha hb =>
      have h3 := untwist 𝒜 ht l s hs h k a b ha hb x
      have h4 : ll l ((eq 𝒜 ht).symm (eq 𝒜 ht x * eq 𝒜 ht (a ⊗ₜ b))) = 0 := hx _
      rw [h4] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left (Units.ne_zero _)
  exact fun a b => this _

end form

end P443355

open P443355 in
theorem OMA.solution : type_of% @OMA.S_mo_443355_c2.main := by
  intro K G A _ _ _ _ _ _ _ 𝒜 _ l s χ π hl hs hχ hN hπ
  have hχs : χ s = 1 := by
    have hne : ∃ a ∈ 𝒜 s, l a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 : ∀ a, l a = 0 := by
        intro a
        induction a using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | add a b h1 h2 => rw [map_add, h1, h2, add_zero]
        | @homogeneous i a =>
          by_cases h : i = s
          · subst h; exact hcon _ a.2
          · exact hs i h _ a.2
      exact one_ne_zero (hl 1 fun y => h0 _)
    obtain ⟨a, ha, hla⟩ := hne
    have h1 := hN s a ha 1
    rw [mul_one, one_mul] at h1
    exact Units.ext (mul_right_cancel₀ hla (by rw [← h1, Units.val_one, one_mul]))
  let t : G → G → Kˣ := fun g h => χ h ^ π g * χ g ^ (-π h)
  have ht : IsBicharacter t := by
    constructor
    · intro g g' h
      simp only [t, map_add, hχ, mul_zpow, zpow_add]
      exact mul_mul_mul_comm _ _ _ _
    · intro g h h'
      simp only [t, map_add, hχ, mul_zpow, neg_add, zpow_add]
      exact mul_mul_mul_comm _ _ _ _
  have h1 : ∀ g, t s g = χ g := fun g => by simp [t, hπ, hχs]
  have h2 : ∀ g, t g s = (χ g)⁻¹ := fun g => by simp [t, hπ, hχs]
  refine ⟨t, ht, Tw 𝒜 ht, inferInstance, inferInstance, eq 𝒜 ht, twisted 𝒜 ht, ?_, ?_, ?_⟩
  · exact ⟨_, nondeg 𝒜 ht l s hs hl, symm_form 𝒜 ht l s χ hs hN h1 h2⟩
  · exact nondeg 𝒜 ht l s hs hl
  · exact symm_form 𝒜 ht l s χ hs hN h1 h2
