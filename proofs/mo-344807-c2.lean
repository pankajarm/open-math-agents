import OMAStatements.S_mo_344807_c2
import Mathlib

namespace P344807
open OMA.S_mo_344807_c2

variable {k K V : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V]

/-- averaging -/
noncomputable def T (ρ : (K ≃ₐ[k] K) →* AddMonoid.End V) (v : V) : V := ∑ σ, ρ σ v

theorem T_inv (ρ : (K ≃ₐ[k] K) →* AddMonoid.End V) (h : Semilinear ρ) (v : V) : T ρ v ∈ invariants ρ h := by
  intro τ
  unfold T
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  rw [Equiv.coe_mulLeft, map_mul]; rfl

theorem span_top (ρ : (K ≃ₐ[k] K) →* AddMonoid.End V) (h : Semilinear ρ) :
    Submodule.span K (invariants ρ h : Set V) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  by_contra hv
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hv
  have h1 : ∀ a : K, ∑ σ : K ≃ₐ[k] K, f (ρ σ v) * σ a = 0 := by
    intro a
    have h2 : f (T ρ (a • v)) = 0 := LinearMap.mem_ker.1 (hf' (Submodule.subset_span (T_inv ρ h _)))
    rw [T, map_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h, map_smul, smul_eq_mul, mul_comm]
  have li := (linearIndependent_monoidHom K K).comp (fun σ : K ≃ₐ[k] K => (σ : K →* K))
    (fun σ τ hst => by ext x; exact DFunLike.congr_fun hst x)
  have := Fintype.linearIndependent_iff.1 li (fun σ => f (ρ σ v)) (by
    ext a
    simpa using h1 a) 1
  rw [map_one] at this
  exact hf this

theorem li (ρ : (K ≃ₐ[k] K) →* AddMonoid.End V) (h : Semilinear ρ) (ι : Type) (b : ι → V)
    (hb : ∀ i, b i ∈ invariants ρ h) (hli : LinearIndependent k b) : LinearIndependent K b := by
  rw [linearIndependent_iff'] at hli ⊢
  intro s c hc i hi
  have h1 : ∀ a : K, Algebra.trace k K (a * c i) = 0 := by
    intro a
    refine hli s (fun i => Algebra.trace k K (a * c i)) ?_ i hi
    have h2 : T ρ (a • ∑ i ∈ s, c i • b i) = 0 := by rw [hc, smul_zero]; simp [T]
    rw [← h2, T]
    simp only [Finset.smul_sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← algebraMap_smul K, trace_eq_sum_automorphisms, Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, h, hb j σ]
  refine (traceForm_nondegenerate k K).1 (c i) fun a => ?_
  rw [Algebra.traceForm_apply, mul_comm]; exact h1 a

theorem descent (ρ : (K ≃ₐ[k] K) →* AddMonoid.End V) (h : Semilinear ρ) (ι : Type) (b : Module.Basis ι k (invariants ρ h)) :
    ∃ c : Module.Basis ι K V, ∀ i, c i = (b i : V) := by
  have h1 : LinearIndependent k fun i => (b i : V) :=
    b.linearIndependent.map' (invariants ρ h).subtype (Submodule.ker_subtype _)
  refine ⟨Module.Basis.mk (li ρ h ι _ (fun i => (b i).2) h1) ?_, fun i => Module.Basis.mk_apply _ _ i⟩
  rw [← span_top ρ h, Submodule.span_le]
  intro v hv
  have h2 := congrArg (invariants ρ h).subtype (b.linearCombination_repr ⟨v, hv⟩)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at h2
  change _ = v at h2
  rw [← h2]
  refine Submodule.sum_mem _ fun i _ => ?_
  change (b.repr ⟨v, hv⟩ i) • (b i : V) ∈ _
  rw [← algebraMap_smul K]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem iso (V W : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : (K ≃ₐ[k] K) →* AddMonoid.End V) (τ : (K ≃ₐ[k] K) →* AddMonoid.End W) (hρ : Semilinear ρ) (hτ : Semilinear τ)
    (hd : Module.finrank K V = Module.finrank K W) : ∃ e : V ≃ₗ[K] W, ∀ σ v, e (ρ σ v) = τ σ (e v) := by
  let _ : Module k V := Module.compHom V (algebraMap k K)
  let _ : Module k W := Module.compHom W (algebraMap k K)
  haveI : IsScalarTower k K V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower k K W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨c, hc⟩ := descent ρ hρ _ (Module.Basis.ofVectorSpace k (invariants ρ hρ))
  obtain ⟨d, hd'⟩ := descent τ hτ _ (Module.Basis.ofVectorSpace k (invariants τ hτ))
  haveI := Module.Finite.finite_basis c
  haveI := Module.Finite.finite_basis d
  rw [Module.finrank_eq_nat_card_basis c, Module.finrank_eq_nat_card_basis d] at hd
  obtain ⟨ε⟩ := Finite.card_eq.1 hd
  have ic : ∀ i σ, ρ σ (c i) = c i := fun i σ => by rw [hc]; exact (Subtype.property _ : _ ∈ invariants ρ hρ) σ
  have id' : ∀ i σ, τ σ (d i) = d i := fun i σ => by rw [hd']; exact (Subtype.property _ : _ ∈ invariants τ hτ) σ
  refine ⟨c.equiv d ε, fun σ v => ?_⟩
  have hv : v ∈ Submodule.span K (Set.range c) := c.mem_span v
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => rw [hρ, map_smul, hx, map_smul, hτ]
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [ic, Module.Basis.equiv_apply, id']

end P344807

open OMA.S_mo_344807_c2 P344807

theorem OMA.solution : type_of% @OMA.S_mo_344807_c2.main := by
  intro k K _ _ _ _ _
  have hs : ∀ (S : Type) [MulAction (K ≃ₐ[k] K) S], Semilinear (onFunctions k K S) := by
    intro S _ σ a f
    ext s
    exact map_mul σ _ _
  refine ⟨fun V _ _ _ _ ρ h ι b => descent ρ h ι b, fun V W _ _ _ _ _ _ ρ τ hρ hτ hd => iso V W ρ τ hρ hτ hd, ?_, ?_⟩
  · intro S S' _ _ _ _ hc
    have := Fintype.ofFinite S
    have := Fintype.ofFinite S'
    refine iso _ _ _ _ (hs S) (hs S') ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc]
  · rintro h1 ⟨e, he⟩
    apply h1
    rw [← IsGalois.card_aut_eq_finrank k K, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => e.injective ?_⟩, ⟨1⟩⟩
    have := he (a * b⁻¹) b
    rwa [inv_mul_cancel_right] at this
