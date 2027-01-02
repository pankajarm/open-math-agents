import OMAStatements.S_mo_350425_c2
import Mathlib

namespace Y3_350425
open OMA.S_mo_350425_c2

section chars
variable {Γ : Type} [Group Γ] [Finite Γ]

abbrev A (Γ : Type) [Group Γ] := MonoidAlgebra ℂ Γ

/-- trace of a group element on a module over the group algebra -/
noncomputable def ch (M : Type) [AddCommGroup M] [Module ℂ M] [Module (A Γ) M] [IsScalarTower ℂ (A Γ) M]
    (g : Γ) : ℂ := LinearMap.trace ℂ M (Algebra.lsmul ℂ ℂ M (MonoidAlgebra.of ℂ Γ g))

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [Module (A Γ) M] [IsScalarTower ℂ (A Γ) M]
  [AddCommGroup N] [Module ℂ N] [Module (A Γ) N] [IsScalarTower ℂ (A Γ) N]

lemma ch_equiv (e : M ≃ₗ[A Γ] N) (g : Γ) : ch M g = ch N g := by
  unfold ch
  rw [← LinearMap.trace_conj' _ (e.restrictScalars ℂ)]
  congr 1
  ext x
  simp [LinearEquiv.conj_apply]

lemma ch_prod [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] (g : Γ) :
    ch (M × N) g = ch M g + ch N g := by
  unfold ch
  rw [← LinearMap.trace_prodMap']
  congr 1

/-- nonzero equivariant map from equality of characters -/
lemma exHom [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] [Nontrivial M]
    (h : ∀ g : Γ, ch M g = ch N g) : ∃ f : M →ₗ[A Γ] N, f ≠ 0 := by
  classical
  have := Fintype.ofFinite Γ
  by_contra hc
  push Not at hc
  let ρ : Representation ℂ Γ M := (Algebra.lsmul ℂ ℂ M : A Γ →ₐ[ℂ] _).toMonoidHom.comp (MonoidAlgebra.of ℂ Γ)
  let σ : Representation ℂ Γ N := (Algebra.lsmul ℂ ℂ N : A Γ →ₐ[ℂ] _).toMonoidHom.comp (MonoidAlgebra.of ℂ Γ)
  have hne : (Nat.card Γ : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have : Invertible (Nat.card Γ : ℂ) := invertibleOfNonzero hne
  have e1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  have e2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  have hch : ∀ g, σ.character g = ρ.character g := fun g => (h g).symm
  simp only [hch] at e1
  rw [e2] at e1
  have z1 : Subsingleton (Representation.IntertwiningMap ρ σ) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ f : Representation.IntertwiningMap ρ σ, ∀ v, f v = 0 := by
      intro f v
      let F : M →ₗ[A Γ] N := MonoidAlgebra.equivariantOfLinearOfComm f.toLinearMap (fun g v => by
        have := f.isIntertwining' g
        exact LinearMap.congr_fun this v)
      have := hc F
      exact LinearMap.congr_fun this v
    ext v
    exact (key a v).trans (key b v).symm
  have z2 : Nontrivial (Representation.IntertwiningMap ρ ρ) := by
    refine ⟨Representation.IntertwiningMap.id ρ, 0, fun h0 => ?_⟩
    obtain ⟨v, hv⟩ := exists_ne (0:M)
    exact hv (congrArg (fun f : Representation.IntertwiningMap ρ ρ => f v) h0)
  have := Module.finrank_pos (R := ℂ) (M := Representation.IntertwiningMap ρ ρ)
  rw [Module.finrank_zero_of_subsingleton (M := Representation.IntertwiningMap ρ σ)] at e1
  have e3 : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 0 := by exact_mod_cast e1
  omega

theorem char_det : ∀ (k : ℕ) (M N : Type) [AddCommGroup M] [Module ℂ M] [Module (A Γ) M] [IsScalarTower ℂ (A Γ) M]
    [AddCommGroup N] [Module ℂ N] [Module (A Γ) N] [IsScalarTower ℂ (A Γ) N]
    [FiniteDimensional ℂ M] [FiniteDimensional ℂ N], Module.finrank ℂ M = k →
    (∀ g : Γ, ch M g = ch N g) → Nonempty (M ≃ₗ[A Γ] N) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M N _ _ _ _ _ _ _ _ _ _ hk h
  rcases subsingleton_or_nontrivial M with hM | hM
  · have h1 := h 1
    have e : ∀ (L : Type) [AddCommGroup L] [Module ℂ L] [Module (A Γ) L] [IsScalarTower ℂ (A Γ) L]
        [FiniteDimensional ℂ L], ch L (1:Γ) = Module.finrank ℂ L := by
      intro L _ _ _ _ _
      unfold ch
      rw [map_one, map_one, LinearMap.trace_one]
    rw [e, e, Module.finrank_zero_of_subsingleton] at h1
    have : Module.finrank ℂ N = 0 := by exact_mod_cast h1.symm
    have : Subsingleton N := Module.finrank_zero_iff.1 this
    exact ⟨{ toFun := 0, invFun := 0, map_add' := by simp, map_smul' := by simp, left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _ }⟩
  · obtain ⟨f, hf⟩ := exHom h
    have : NeZero (Nat.card Γ : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
    obtain ⟨C, hC⟩ := MonoidAlgebra.Submodule.exists_isCompl (LinearMap.ker f)
    obtain ⟨D, hD⟩ := MonoidAlgebra.Submodule.exists_isCompl (LinearMap.range f)
    let e1 : (LinearMap.ker f × LinearMap.range f) ≃ₗ[A Γ] M :=
      ((LinearEquiv.refl _ _).prodCongr
        (f.quotKerEquivRange.symm.trans (Submodule.quotientEquivOfIsCompl _ _ hC))).trans
        (Submodule.prodEquivOfIsCompl _ _ hC)
    let e2 : (D × LinearMap.range f) ≃ₗ[A Γ] N := Submodule.prodEquivOfIsCompl _ _ hD.symm
    have fd : ∀ (L : Type) [AddCommGroup L] [Module ℂ L] [Module (A Γ) L] [IsScalarTower ℂ (A Γ) L]
        [FiniteDimensional ℂ L] (P : Submodule (A Γ) L), FiniteDimensional ℂ P := fun L _ _ _ _ _ P =>
      inferInstanceAs (FiniteDimensional ℂ (P.restrictScalars ℂ))
    have i1 := fd _ (LinearMap.ker f)
    have i2 := fd _ (LinearMap.range f)
    have i3 := fd _ D
    have hlt : Module.finrank ℂ (LinearMap.ker f) < k := by
      rw [← hk]
      refine Submodule.finrank_lt (s := (LinearMap.ker f).restrictScalars ℂ) ?_
      intro ht
      apply hf
      ext v
      have : v ∈ (LinearMap.ker f).restrictScalars ℂ := ht ▸ Submodule.mem_top
      exact this
    obtain ⟨e⟩ := ih _ hlt (LinearMap.ker f) D rfl (fun g => by
      have a := ch_equiv e1 g
      have b := ch_equiv e2 g
      rw [ch_prod] at a b
      have := h g
      rw [← a, ← b] at this
      exact add_right_cancel this)
    exact ⟨e1.symm.trans ((e.prodCongr (LinearEquiv.refl _ _)).trans e2)⟩

lemma iso_of_trace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ σ : Γ →* Module.End ℂ V) (h : ∀ g, LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ V (σ g)) :
    AreIso ρ σ := by
  let ρ' : Representation ℂ Γ V := ρ
  let σ' : Representation ℂ Γ V := σ
  have hc : ∀ g : Γ, ch ρ'.asModule g = ch σ'.asModule g := by
    intro g
    have a : ∀ τ : Representation ℂ Γ V, ch τ.asModule g = LinearMap.trace ℂ V (τ g) := by
      intro τ
      unfold ch
      rw [← LinearMap.trace_conj' _ τ.asModuleEquiv]
      congr 1
      ext v
      simp [LinearEquiv.conj_apply]
      rfl
    rw [a, a]; exact h g
  obtain ⟨e⟩ := char_det _ ρ'.asModule σ'.asModule rfl hc
  refine ⟨(ρ'.asModuleEquiv.symm.trans (e.restrictScalars ℂ)).trans σ'.asModuleEquiv, fun x v => ?_⟩
  have h1 : ρ'.asModuleEquiv.symm (ρ x v) = MonoidAlgebra.of ℂ Γ x • ρ'.asModuleEquiv.symm v :=
    Representation.asModuleEquiv_symm_map_rho ρ' x v
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, h1, map_smul,
    Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  rfl

end chars

section example6
open Equiv

def klein (p q : Perm (Fin 6)) (x : Multiplicative (ZMod 2 × ZMod 2)) : Perm (Fin 6) :=
  p ^ (x.toAdd.1.val) * q ^ (x.toAdd.2.val)

def p1 : Perm (Fin 6) := swap 0 1 * swap 2 3
def q1 : Perm (Fin 6) := swap 0 2 * swap 1 3
def q2 : Perm (Fin 6) := swap 0 1 * swap 4 5

def psi1 : Multiplicative (ZMod 2 × ZMod 2) →* Perm (Fin 6) where
  toFun := klein p1 q1
  map_one' := by decide +kernel
  map_mul' := by decide +kernel
def psi2 : Multiplicative (ZMod 2 × ZMod 2) →* Perm (Fin 6) where
  toFun := klein p1 q2
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

lemma nconj : ¬ AreConj psi1 psi2 := by
  rintro ⟨g, hg⟩
  have h : ∀ x, psi2 x (g 4) = g 4 := by
    intro x
    rw [hg x]
    have : ∀ x, psi1 x 4 = 4 := by decide +kernel
    simp [this]
  have : ∀ i : Fin 6, ∃ x, psi2 x i ≠ i := by decide +kernel
  obtain ⟨x, hx⟩ := this (g 4)
  exact hx (h x)

lemma eltconj (x) : ∃ g, psi2 x = g * psi1 x * g⁻¹ := by
  have : ∀ x, psi2 x = 1 * psi1 x * 1⁻¹ ∨ psi2 x = (swap 3 5 * (swap 1 2 * swap 1 4)) * psi1 x * (swap 3 5 * (swap 1 2 * swap 1 4))⁻¹
      ∨ psi2 x = (swap 0 4 * swap 0 1 * swap 0 5 * swap 0 2) * psi1 x * (swap 0 4 * swap 0 1 * swap 0 5 * swap 0 2)⁻¹ := by decide +kernel
  rcases this x with h | h | h <;> exact ⟨_, h⟩

lemma parta (I V : Type) [Fintype I] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : (I → Perm (Fin 6)) →* Module.End ℂ V) :
    AreIso (ρ.comp (psi1.compLeft I)) (ρ.comp (psi2.compLeft I)) := by
  classical
  have : Finite (I → Multiplicative (ZMod 2 × ZMod 2)) := Pi.finite
  apply iso_of_trace
  intro γ
  choose g hg using eltconj
  have : psi2.compLeft I γ = (fun i => g (γ i)) * psi1.compLeft I γ * (fun i => g (γ i))⁻¹ := by
    ext1 i
    simp [hg (γ i)]
  simp only [MonoidHom.comp_apply, this]
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
end example6

section partb
variable {Γ G : Type} [Group Γ] [Group G]

lemma fwd {ψ₁ ψ₂ : Γ →* G} (h : AreConj ψ₁ ψ₂) (I V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : (I → G) →* Module.End ℂ V) (x : V) (ξ : Module.Dual ℂ V)
    (hx : ∀ g : G, ρ (fun _ => g) x = x) (hξ : ∀ (g : G) (v : V), ξ (ρ (fun _ => g) v) = ξ v)
    (γ : I → Γ) : ξ (ρ (fun i => ψ₁ (γ i)) x) = ξ (ρ (fun i => ψ₂ (γ i)) x) := by
  obtain ⟨g, hg⟩ := h
  have : (fun i => ψ₂ (γ i)) = (fun _ => g) * (fun i => ψ₁ (γ i)) * (fun _ => g⁻¹) := by
    ext1 i; simp [hg]
  rw [this, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hξ]

/-- right translation on functions -/
def tr (H : Type) [Group H] : H →* Module.End ℂ (H → ℂ) where
  toFun h := LinearMap.funLeft ℂ ℂ (fun y => y * h)
  map_one' := by ext; simp [LinearMap.funLeft]
  map_mul' a b := by ext; simp [LinearMap.funLeft, mul_assoc]

lemma bwd [Finite G] {ψ₁ ψ₂ : Γ →* G}
    (h : ∀ (I V : Type) [Fintype I] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : (I → G) →* Module.End ℂ V) (x : V) (ξ : Module.Dual ℂ V),
          (∀ g : G, ρ (fun _ => g) x = x) → (∀ (g : G) (v : V), ξ (ρ (fun _ => g) v) = ξ v) →
          ∀ γ : I → Γ, ξ (ρ (fun i => ψ₁ (γ i)) x) = ξ (ρ (fun i => ψ₂ (γ i)) x)) : AreConj ψ₁ ψ₂ := by
  classical
  have := Fintype.ofFinite G
  by_contra hc
  unfold AreConj at hc
  push Not at hc
  choose γ0 hγ0 using hc
  let γ : Option G → Γ := fun o => o.elim 1 γ0
  let u : Option G → G := fun i => ψ₁ (γ i)
  let S : (Option G → G) → Prop := fun y => ∃ a b : G, y = fun i => a * u i * b
  let x : (Option G → G) → ℂ := fun y => if S y then 1 else 0
  let ξ : Module.Dual ℂ ((Option G → G) → ℂ) := ∑ d : G, LinearMap.proj (fun _ => d)
  have hxi : ∀ v, ξ v = ∑ d : G, v (fun _ => d) := fun v => by simp [ξ]
  have htr : ∀ (k : Option G → G) v y, tr (Option G → G) k v y = v (y * k) := fun _ _ _ => rfl
  have hS1 : ∀ y g, S (y * fun _ => g) ↔ S y := by
    intro y g
    constructor
    · rintro ⟨a, b, hy⟩
      refine ⟨a, b * g⁻¹, funext fun i => ?_⟩
      have := congrFun hy i
      simp only [Pi.mul_apply] at this
      rw [← mul_assoc, ← this]; simp
    · rintro ⟨a, b, rfl⟩
      exact ⟨a, b * g, funext fun i => by simp [mul_assoc]⟩
  have hS2 : ∀ y g, S ((fun _ => g) * y) ↔ S y := by
    intro y g
    constructor
    · rintro ⟨a, b, hy⟩
      refine ⟨g⁻¹ * a, b, funext fun i => ?_⟩
      have := congrFun hy i
      simp only [Pi.mul_apply] at this
      rw [mul_assoc, mul_assoc, ← mul_assoc a, ← this]; simp
    · rintro ⟨a, b, rfl⟩
      exact ⟨g * a, b, funext fun i => by simp [mul_assoc]⟩
  have key := h (Option G) ((Option G → G) → ℂ) (tr _) x ξ
    (fun g => by ext y; rw [htr]; simp only [x, hS1])
    (fun g v => by
      simp only [hxi, htr]
      exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun d => rfl)) γ
  simp only [hxi, htr, x, hS2] at key
  have s1 : S (fun i => ψ₁ (γ i)) := ⟨1, 1, by simp [u]⟩
  rw [if_pos s1] at key
  have s2 : S (fun i => ψ₂ (γ i)) := by
    by_contra hn
    rw [if_neg hn] at key
    simp at key
  obtain ⟨a, b, hab⟩ := s2
  have h0 := congrFun hab none
  simp only [u, γ, Option.elim, map_one, mul_one] at h0
  have hb : b = a⁻¹ := (inv_eq_of_mul_eq_one_right h0.symm).symm
  have h1 := congrFun hab (some a)
  simp only [u, γ, Option.elim, hb] at h1
  exact hγ0 a h1
end partb

end Y3_350425

open Y3_350425 in
theorem OMA.solution : type_of% @OMA.S_mo_350425_c2.main := by
  refine ⟨⟨psi1, psi2, nconj, ?_⟩, ?_⟩
  · intro I V _ _ _ _ ρ
    exact parta I V ρ
  · intro Γ G _ _ _ ψ₁ ψ₂
    refine ⟨fun h I V _ _ _ _ ρ x ξ hx hξ γ => fwd h I V ρ x ξ hx hξ γ, fun h => bwd ?_⟩
    intro I V _ _ _ _
    exact h I V
