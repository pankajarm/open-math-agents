import OMAStatements.S_arxiv_2405_19506_c2
import Mathlib

namespace Stb
open OMA.S_arxiv_2405_19506_c2 TensorProduct Polynomial Module

section
variable {p n : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]

lemma choose_ne (m : ℕ) : ∀ j, j < p ^ m → ((p ^ m - 1).choose j : k) ≠ 0 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj h
    apply ih (by omega)
    have h1 : (p ^ m - 1 + 1).choose (j + 1) = (p ^ m - 1).choose j + (p ^ m - 1).choose (j + 1) :=
      Nat.choose_succ_succ _ _
    have h2 : p ^ m - 1 + 1 = p ^ m := by omega
    rw [h2] at h1
    have h3 : ((p ^ m).choose (j + 1) : k) = 0 :=
      (CharP.cast_eq_zero_iff k p _).2 (hp.out.dvd_choose_pow (by omega) (by omega))
    rw [h1, Nat.cast_add, h, add_zero] at h3
    exact h3

lemma indep_pow {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → k) (ha : Function.Injective a) (m : ℕ)
    (hc : Fintype.card ι = p ^ m) :
    LinearIndependent k fun i => (X + C (a i)) ^ (p ^ m - 1) := by
  have hq : 0 < p ^ m := pow_pos hp.out.pos m
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have h1 : ∀ j, j < p ^ m → ∑ i, c i * a i ^ j = 0 := by
    intro j hj
    have h2 := congrArg (fun f => coeff f (p ^ m - 1 - j)) h
    simp only [finsetSum_coeff, coeff_smul, coeff_X_add_C_pow, smul_eq_mul, coeff_zero] at h2
    have h3 : p ^ m - 1 - (p ^ m - 1 - j) = j := by omega
    rw [h3] at h2
    have h4 : (∑ i, c i * a i ^ j) * ((p ^ m - 1).choose (p ^ m - 1 - j) : k) = 0 := by
      rw [← h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact (mul_eq_zero.1 h4).resolve_right (choose_ne m _ (by omega))
  have h5 : ∀ P : k[X], P.natDegree < p ^ m → ∑ i, c i * P.eval (a i) = 0 := by
    intro P hP
    simp only [eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := h1 j (by have := Finset.mem_range.1 hj; omega)
    calc ∑ i, c i * (P.coeff j * a i ^ j) = P.coeff j * ∑ i, c i * a i ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have h6 := h5 (Lagrange.basis Finset.univ a i) (by
    rw [Lagrange.natDegree_basis ha.injOn (Finset.mem_univ i), Finset.card_univ, hc]; omega)
  rw [Finset.sum_eq_single i] at h6
  · rwa [Lagrange.eval_basis_self ha.injOn (Finset.mem_univ i), mul_one] at h6
  · intro j _ hji
    rw [Lagrange.eval_basis_of_ne (Ne.symm hji) (Finset.mem_univ j), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma finrank_deg (N : ℕ) : finrank k (degreeLT k N) = N := by
  rw [(degreeLTEquiv k N).finrank_eq]; simp

instance (N : ℕ) : FiniteDimensional k (degreeLT k N) :=
  LinearEquiv.finiteDimensional (degreeLTEquiv k N).symm

lemma card_E (m : ℕ) : Fintype.card (E p m) = p ^ m := by
  rw [Fintype.card_multiplicative]; simp [ZMod.card]

lemma trans_apply (l : (Fin n → ZMod p) →+ k) (N : ℕ) (g : E p n) (f : degreeLT k N) :
    ((translation l N g f : degreeLT k N) : k[X]) = taylor (l g.toAdd) (f : k[X]) := rfl

theorem free_one (l : (Fin n → ZMod p) →+ k) (hl : Function.Injective l) :
    ∃ b : Basis (Unit × E p n) k (degreeLT k (p ^ n)), IsFreeBasis (translation l (p ^ n)) b := by
  classical
  have hq : 0 < p ^ n := pow_pos hp.out.pos n
  let w : Unit × E p n → degreeLT k (p ^ n) := fun x => ⟨(X + C (l x.2.toAdd)) ^ (p ^ n - 1), by
    rw [mem_degreeLT, degree_pow, degree_X_add_C, nsmul_one]
    exact_mod_cast (by omega : p ^ n - 1 < p ^ n)⟩
  have hw : LinearIndependent k w := by
    apply LinearIndependent.of_comp (degreeLT k (p ^ n)).subtype
    exact indep_pow (fun x : Unit × E p n => l x.2.toAdd)
      (fun x y h => Prod.ext rfl (Multiplicative.toAdd.injective (hl h))) n (by
        rw [Fintype.card_prod, card_E]; simp)
  have hcard : Fintype.card (Unit × E p n) = finrank k (degreeLT k (p ^ n)) := by
    rw [Fintype.card_prod, card_E, finrank_deg]; simp
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hw hcard, fun g h j => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  apply Subtype.ext
  rw [trans_apply]
  simp only [w]
  rw [taylor_pow, map_add, taylor_X, taylor_C, toAdd_mul, map_add, C_add]
  ring

end

/-- A representation tensored with a free one is free. -/
lemma free_tensor {k G V M J ι : Type} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] [Fintype J] [Fintype ι] (B : Basis ι k V)
    (ρ : Representation k G V) (τ : Representation k G M) (b : Basis (J × G) k M) (hb : IsFreeBasis τ b) :
    ∃ u : Basis ((ι × J) × G) k (V ⊗[k] M), IsFreeBasis (ρ.tprod τ) u := by
  classical
  let v : (ι × J) × G → V ⊗[k] M := fun x => ρ x.2 (B x.1.1) ⊗ₜ b (x.1.2, x.2)
  have hfin : FiniteDimensional k V := Module.Finite.of_basis B
  have hfin' : FiniteDimensional k M := Module.Finite.of_basis b
  have hspan : ⊤ ≤ Submodule.span k (Set.range v) := by
    have h1 : ∀ (j : J) (h : G) (y : V), y ⊗ₜ[k] b (j, h) ∈ Submodule.span k (Set.range v) := by
      intro j h y
      have h2 : y = ρ h (ρ h⁻¹ y) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [h2, ← B.sum_repr (ρ h⁻¹ y), map_sum, TensorProduct.sum_tmul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, ← TensorProduct.smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨((i, j), h), rfl⟩)
    intro t _
    induction t with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
    | tmul y m =>
      rw [← b.sum_repr m, TensorProduct.tmul_sum]
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (h1 x.1 x.2 y)
  have hcard : Fintype.card ((ι × J) × G) = finrank k (V ⊗[k] M) := by
    rw [finrank_tensorProduct, finrank_eq_card_basis B, finrank_eq_card_basis b]
    simp only [Fintype.card_prod]; ring
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hspan hcard, fun g h j => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  simp only [v]
  rw [Representation.tprod_apply, TensorProduct.map_tmul, hb, map_mul, Module.End.mul_apply]

/-- A finite free representation is a direct sum of copies of any free representation of rank one. -/
lemma free_sum {k G V W S : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Fintype S] (ρ : Representation k G V) (τ : Representation k G W)
    (u : Basis (S × G) k W) (hu : IsFreeBasis τ u) (w : Basis (Unit × G) k V) (hw : IsFreeBasis ρ w) :
    ∃ (d : ℕ) (e : W ≃ₗ[k] (Fin d → V)), ∀ g t, e (τ g t) = fun i => ρ g (e t i) := by
  classical
  let c := Fintype.equivFin S
  let P : Basis (Σ _ : Fin (Fintype.card S), Unit × G) k (Fin (Fintype.card S) → V) := Pi.basis fun _ => w
  let r : S × G ≃ Σ _ : Fin (Fintype.card S), Unit × G :=
    { toFun := fun x => ⟨c x.1, ((), x.2)⟩
      invFun := fun y => (c.symm y.1, y.2.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  let e := u.equiv P r
  have he : ∀ s h, e (u (s, h)) = Pi.single (c s) (w ((), h)) := by
    intro s h
    simp only [e, Basis.equiv_apply, P, r, Equiv.coe_fn_mk, Pi.basis_apply]
  refine ⟨Fintype.card S, e, fun g t => ?_⟩
  let R : (Fin (Fintype.card S) → V) →ₗ[k] (Fin (Fintype.card S) → V) :=
    LinearMap.pi fun i => ρ g ∘ₗ LinearMap.proj i
  have h1 : e.toLinearMap ∘ₗ τ g = R ∘ₗ e.toLinearMap := by
    apply u.ext
    rintro ⟨s, h⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hu, he, he]
    funext i
    simp only [R, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    by_cases hi : i = c s
    · subst hi; rw [Pi.single_eq_same, Pi.single_eq_same, hw]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]
  exact LinearMap.congr_fun h1 t

lemma both {k G V M J ι V' : Type} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
    [AddCommGroup M] [Module k M] [AddCommGroup V'] [Module k V'] [Fintype J] [Fintype ι] (B : Basis ι k V)
    (ρ : Representation k G V) (τ : Representation k G M) (b : Basis (J × G) k M) (hb : IsFreeBasis τ b)
    (σ : Representation k G V') (w : Basis (Unit × G) k V') (hw : IsFreeBasis σ w) :
    ∃ (d : ℕ) (e : (V ⊗[k] M) ≃ₗ[k] (Fin d → V')), ∀ g t, e ((ρ.tprod τ) g t) = fun i => σ g (e t i) := by
  obtain ⟨u, hu⟩ := free_tensor B ρ τ b hb
  exact free_sum σ (ρ.tprod τ) u hu w hw

end Stb

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506_c2.main := by
  intro p n _ k _ _ l hl
  have h1 := Stb.free_one l hl
  refine ⟨h1, ?_⟩
  intro M J _ _ _ ρ b hb
  have : Fintype J := Fintype.ofFinite J
  obtain ⟨w, hw⟩ := h1
  exact Stb.both (Module.finBasis k (Polynomial.degreeLT k (p ^ n)))
    (OMA.S_arxiv_2405_19506_c2.translation l (p ^ n)) ρ b hb
    (OMA.S_arxiv_2405_19506_c2.translation l (p ^ (n + 1))) w hw
