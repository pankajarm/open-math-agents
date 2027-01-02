import OMAStatements.S_mo_379113_c2
import Mathlib

/-! Schur orthogonality of matrix coefficients gives one composition; semisimplicity of the group algebra gives injectivity, hence the other. -/

namespace FinPlancherel
open Representation OMA.S_mo_379113_c2

variable {G : Type} [Group G] [Fintype G]

section schur
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]

/-- The averaged map, an intertwiner. -/
noncomputable def avg (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (X : V →ₗ[ℂ] W) : IntertwiningMap ρ σ where
  toLinearMap := ∑ g, σ g ∘ₗ X ∘ₗ ρ g⁻¹
  isIntertwining' a := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft a)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulLeft, map_mul σ, mul_inv_rev, Module.End.mul_apply]
    rw [map_mul ρ, Module.End.mul_apply, ← Module.End.mul_apply (ρ a⁻¹), ← map_mul ρ]; simp

lemma avg_apply (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (X : V →ₗ[ℂ] W) (v : V) :
    avg ρ σ X v = ∑ g, σ g (X (ρ g⁻¹ v)) := by
  change (∑ g, σ g ∘ₗ X ∘ₗ ρ g⁻¹) v = _
  simp

lemma avg_self (ρ : Representation ℂ G V) [IsIrreducible ρ] (X : V →ₗ[ℂ] V) (v : V) :
    (Module.finrank ℂ V : ℂ) • ∑ g, ρ g (X (ρ g⁻¹ v)) = (Fintype.card G * LinearMap.trace ℂ V X) • v := by
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 (avg ρ ρ X)
  have h1 : ∀ v, ∑ g, ρ g (X (ρ g⁻¹ v)) = c • v := fun v => by
    rw [← avg_apply, ← hc]; rfl
  have h2 : (∑ g, ρ g ∘ₗ X ∘ₗ ρ g⁻¹) = c • LinearMap.id := by
    ext v; simpa using h1 v
  have h3 := congrArg (LinearMap.trace ℂ V) h2
  rw [map_sum, map_smul, LinearMap.trace_id] at h3
  have h4 : ∀ g, LinearMap.trace ℂ V (ρ g ∘ₗ X ∘ₗ ρ g⁻¹) = LinearMap.trace ℂ V X := fun g => by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    have : ρ g⁻¹ ∘ₗ ρ g = LinearMap.id := by
      change ρ g⁻¹ * ρ g = 1
      rw [← map_mul]; simp
    rw [this, LinearMap.comp_id]
  simp only [h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul] at h3
  rw [h1, smul_smul, h3, mul_comm c]

lemma avg_ne (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [IsIrreducible ρ] [IsIrreducible σ]
    (h : IsEmpty (Representation.Equiv ρ σ)) (X : V →ₗ[ℂ] W) (v : V) : ∑ g, σ g (X (ρ g⁻¹ v)) = 0 := by
  rw [← avg_apply, Subsingleton.elim (avg ρ σ X) 0]; rfl

/-- Endomorphisms are sums of rank one maps. -/
lemma rankOne (P : Module.End ℂ V → Prop) (h1 : ∀ (φ : Module.Dual ℂ V) (w : V), P (φ.smulRight w))
    (h2 : ∀ A B, P A → P B → P (A + B)) (A : Module.End ℂ V) : P A := by
  have h0 : P 0 := by simpa using h1 0 0
  let b := Module.finBasis ℂ V
  have e : A = ∑ i, (b.coord i).smulRight (A (b i)) := by
    ext v
    have := congrArg A (b.sum_repr v)
    rw [map_sum] at this
    simpa using this.symm
  rw [e]
  exact Finset.sum_induction _ P h2 h0 fun i _ => h1 _ _

lemma tr_rank (φ : Module.Dual ℂ V) (w : V) (B : Module.End ℂ V) :
    LinearMap.trace ℂ V (B * φ.smulRight w) = φ (B w) := by
  have : B * φ.smulRight w = φ.smulRight (B w) := by ext v; simp
  rw [this, LinearMap.trace_smulRight]

lemma orth_self (ρ : Representation ℂ G V) [IsIrreducible ρ] (A : Module.End ℂ V) :
    (Module.finrank ℂ V : ℂ) • ∑ g, LinearMap.trace ℂ V (ρ g⁻¹ * A) • ρ g = (Fintype.card G : ℂ) • A := by
  refine rankOne (fun A => (Module.finrank ℂ V : ℂ) • ∑ g, LinearMap.trace ℂ V (ρ g⁻¹ * A) • ρ g = (Fintype.card G : ℂ) • A)
    (fun φ w => ?_) (fun A B hA hB => ?_) A
  · ext v
    have := avg_self ρ (φ.smulRight v) w
    simp only [tr_rank]
    simpa [LinearMap.trace_smulRight, smul_smul] using this
  · simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, smul_add, hA, hB]

lemma orth_ne (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [IsIrreducible ρ] [IsIrreducible σ]
    (h : IsEmpty (Representation.Equiv ρ σ)) (A : Module.End ℂ V) :
    ∑ g, LinearMap.trace ℂ V (ρ g⁻¹ * A) • σ g = 0 := by
  refine rankOne (fun A => ∑ g, LinearMap.trace ℂ V (ρ g⁻¹ * A) • σ g = 0) (fun φ w => ?_) (fun A B hA hB => ?_) A
  · ext v
    have := avg_ne ρ σ h (φ.smulRight v) w
    simp only [tr_rank]
    simpa using this
  · simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, hA, hB, add_zero]

end schur

/-- An element of the group algebra killed by all irreducible representations is zero. -/
lemma alg_zero (a : MonoidAlgebra ℂ G)
    (h : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W), IsIrreducible σ → σ.asAlgebraHom a = 0) :
    a = 0 := by
  haveI : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have key : ∀ x ∈ (⊤ : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)), a * x = 0 := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top, sSup_eq_iSup']
    intro x hx
    refine Submodule.iSup_induction _ (motive := fun x => a * x = 0) hx (fun S x hx => ?_) (by simp) fun x y hx hy => by
      rw [mul_add, hx, hy, add_zero]
    have hS : IsSimpleModule (MonoidAlgebra ℂ G) S.1 := S.2
    have := @h (RestrictScalars ℂ (MonoidAlgebra ℂ G) S.1) (inferInstanceAs (AddCommGroup S.1))
      (RestrictScalars.module ℂ (MonoidAlgebra ℂ G) S.1) (ofModule S.1) ((isSimpleModule_iff_irreducible_ofModule (k := ℂ) (G := G) S.1).1 hS)
    have h2 := ofModule_asAlgebraHom_apply_apply (k := ℂ) (G := G) (M := S.1) a
      ((RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) S.1).symm ⟨x, hx⟩)
    erw [this] at h2
    have h3 := congrArg (fun y => ((RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) S.1) y : MonoidAlgebra ℂ G)) h2
    simp only [AddEquiv.apply_symm_apply] at h3
    exact h3.symm
  simpa using key 1 trivial

section main
variable {ι : Type} [Fintype ι] {V : ι → Type}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i))

lemma coef_apply (f : G → ℂ) (i A) : coef ρ f i A = ∑ g, f g * LinearMap.trace ℂ (V i) (ρ i g⁻¹ * A) := by
  simp [coef, LinearMap.sum_apply]

lemma coef_eq (f : G → ℂ) (i A) : coef ρ f i A = LinearMap.trace ℂ (V i) (fourierOp ρ f i * A) := by
  rw [coef_apply, fourierOp, Finset.sum_mul, map_sum]
  simp

lemma card_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

lemma coef_synth (hi : ∀ i, IsIrreducible (ρ i)) (hp : Pairwise fun i j => IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (h) : coef ρ (synth ρ h) = h := by
  classical
  funext i; ext1 A
  have e : ∀ j, mass G (V j) * h j (∑ g, LinearMap.trace ℂ (V i) (ρ i g⁻¹ * A) • ρ j g) =
      if j = i then h i A else 0 := fun j => by
    haveI := hi i; haveI := hi j
    split_ifs with hj
    · subst hj
      have := congrArg (h j) (orth_self (ρ j) A)
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      rw [mass, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ card_ne]
    · rw [orth_ne (ρ i) (ρ j) (hp (Ne.symm hj)) A, map_zero, mul_zero]
  rw [coef_apply]
  calc _ = ∑ j, mass G (V j) * h j (∑ g, LinearMap.trace ℂ (V i) (ρ i g⁻¹ * A) • ρ j g) := by
        simp only [synth, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ => by ring
    _ = h i A := by rw [Finset.sum_congr rfl fun j _ => e j]; simp

lemma coef_inj (hc : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W), IsIrreducible σ →
      ∃ i, Nonempty (Representation.Equiv (ρ i) σ)) (f : G → ℂ) (h : ∀ i, fourierOp ρ f i = 0) : f = 0 := by
  classical
  have ha : (∑ g, f g • MonoidAlgebra.single g⁻¹ (1 : ℂ)) = 0 := by
    refine alg_zero _ fun W _ _ σ hσ => ?_
    obtain ⟨i, ⟨e⟩⟩ := hc W σ hσ
    ext w
    obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
    have h1 := congrArg (fun T => e.toLinearEquiv (T v)) (h i)
    simp only [fourierOp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, LinearMap.zero_apply, map_zero] at h1
    simp only [map_sum, map_smul, asAlgebraHom_single_one, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    exact (IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g⁻¹ v).symm
  funext g
  have := congrArg (fun a => a.coeff g⁻¹) ha
  simpa [Finsupp.single_apply] using this

lemma synth_coef (hi : ∀ i, IsIrreducible (ρ i)) (hp : Pairwise fun i j => IsEmpty (Representation.Equiv (ρ i) (ρ j)))
    (hc : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W), IsIrreducible σ →
      ∃ i, Nonempty (Representation.Equiv (ρ i) σ)) (f) : synth ρ (coef ρ f) = f := by
  rw [← sub_eq_zero]
  refine coef_inj ρ hc _ fun i => ?_
  have h1 : ∀ A, LinearMap.trace ℂ (V i) (fourierOp ρ (synth ρ (coef ρ f) - f) i * A) = 0 := fun A => by
    rw [← coef_eq, coef_apply]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [← coef_apply, ← coef_apply, coef_synth ρ hi hp, sub_self]
  ext v
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  rw [← tr_rank]; exact h1 _

lemma adj (hu : ∀ i g v, ‖ρ i g v‖ = ‖v‖) (f : G → ℂ) (i) :
    LinearMap.adjoint (fourierOp ρ f i) = ∑ g, star (f g) • ρ i g := by
  have h : ∀ g, LinearMap.adjoint (ρ i g⁻¹) = ρ i g := fun g => by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    let L : V i →ₗᵢ[ℂ] V i := ⟨ρ i g, hu i g⟩
    have := L.inner_map_map x (ρ i g⁻¹ y)
    have e : L (ρ i g⁻¹ y) = y := by
      change (ρ i g * ρ i g⁻¹) y = y
      rw [← map_mul]; simp
    rw [e] at this; exact this
  rw [fourierOp, map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [LinearMap.adjoint.map_smulₛₗ, h]; rfl

end main
end FinPlancherel

open FinPlancherel OMA.S_mo_379113_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_379113_c2.main := by
  intro G _ _ ι _ V _ _ _ ρ hi hu hp hc
  refine ⟨synth_coef ρ hi hp hc, coef_synth ρ hi hp, coef_eq ρ, fun f => ?_, fun f a b i A => ?_⟩
  · have h1 : ∀ g, ((‖f g‖ ^ 2 : ℝ) : ℂ) = ∑ i, mass G (V i) * LinearMap.trace ℂ (V i) (fourierOp ρ f i * (star (f g) • ρ i g)) := fun g => by
      have := congrFun (synth_coef ρ hi hp hc f) g
      have e : ((‖f g‖ ^ 2 : ℝ) : ℂ) = star (f g) * f g := by
        rw [mul_comm]; simpa using (Complex.mul_conj' (f g)).symm
      have e' : star (f g) * f g = star (f g) * synth ρ (coef ρ f) g := by rw [this]
      rw [e, e', synth, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coef_eq, mul_smul_comm, map_smul, smul_eq_mul]; ring
    rw [Complex.ofReal_sum]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adj ρ hu, Finset.mul_sum, map_sum, Finset.mul_sum]
  · rw [coef_apply, coef_apply, ← Equiv.sum_comp ((Equiv.mulLeft a⁻¹).trans (Equiv.mulRight b⁻¹))]
    refine Finset.sum_congr rfl fun g _ => ?_
    have e : a * (a⁻¹ * g * b⁻¹) * b = g := by group
    have e2 : (a⁻¹ * g * b⁻¹)⁻¹ = b * g⁻¹ * a := by group
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
    rw [e, e2, map_mul (ρ i), map_mul (ρ i), mul_assoc, mul_assoc, LinearMap.trace_mul_comm ℂ (ρ i b)]
    simp only [mul_assoc]
