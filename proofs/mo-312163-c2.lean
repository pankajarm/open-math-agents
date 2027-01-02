import OMAStatements.S_mo_312163_c2
import Mathlib

namespace P312163
open OMA.S_mo_312163_c2
open scoped InnerProductSpace

theorem frTrace_eq {V : Type} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (h : ∀ x, T x ∈ W) : frTrace T = LinearMap.trace ℂ W (T.restrict fun x _ => h x) := by
  have hle : LinearMap.range T ≤ W := by rintro _ ⟨x, rfl⟩; exact h x
  haveI : FiniteDimensional ℂ (LinearMap.range T) := Submodule.finiteDimensional_of_le hle
  have h1 := LinearMap.trace_comp_comm' (R := ℂ) (Submodule.inclusion hle) (T.rangeRestrict ∘ₗ W.subtype)
  exact h1

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem frTrace_add (S T : V →ₗ[ℂ] V) [FiniteDimensional ℂ (LinearMap.range S)] [FiniteDimensional ℂ (LinearMap.range T)] :
    frTrace (S + T) = frTrace S + frTrace T := by
  let W := LinearMap.range S ⊔ LinearMap.range T
  have hS : ∀ x, S x ∈ W := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  have hT : ∀ x, T x ∈ W := fun x => Submodule.mem_sup_right ⟨x, rfl⟩
  rw [frTrace_eq S W hS, frTrace_eq T W hT, frTrace_eq (S + T) W fun x => W.add_mem (hS x) (hT x), ← map_add]
  rfl

theorem frTrace_smul (c : ℂ) (T : V →ₗ[ℂ] V) [FiniteDimensional ℂ (LinearMap.range T)] :
    frTrace (c • T) = c * frTrace T := by
  have hT : ∀ x, T x ∈ LinearMap.range T := fun x => ⟨x, rfl⟩
  rw [frTrace_eq T _ hT, frTrace_eq (c • T) _ fun x => Submodule.smul_mem _ c (hT x), ← smul_eq_mul, ← map_smul]
  rfl

theorem frTrace_pos (T S : V →ₗ[ℂ] V) [FiniteDimensional ℂ (LinearMap.range T)]
    (h : ∀ v w, ⟪S v, w⟫_ℂ = ⟪v, T w⟫_ℂ) (hT : T ≠ 0) : 0 < (frTrace (T * S)).re ∧ (frTrace (T * S)).im = 0 := by
  let W := LinearMap.range T
  let b := stdOrthonormalBasis ℂ W
  have e : frTrace (T * S) = ((∑ i, ‖S (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [frTrace_eq (T * S) W fun x => ⟨S x, rfl⟩, LinearMap.trace_eq_sum_inner _ b]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_inner]
    change ⟪(b i : V), T (S (b i))⟫_ℂ = _
    rw [← h, inner_self_eq_norm_sq_to_K]
    rfl
  rw [e]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => by positivity) fun h0 => hT ?_
  have h1 : ∀ i, S (b i) = 0 := fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0.symm i (Finset.mem_univ i)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have h2 : S ∘ₗ W.subtype = 0 := b.toBasis.ext fun i => by simpa using h1 i
  ext x
  have h3 : S (T x) = 0 := congrArg (fun A => A (⟨T x, x, rfl⟩ : W)) h2
  have h4 : ⟪T x, T x⟫_ℂ = 0 := by rw [← h, h3, inner_zero_left]
  exact inner_self_eq_zero.1 h4

end P312163

open OMA.S_mo_312163_c2 P312163 in
theorem OMA.solution : type_of% @OMA.S_mo_312163_c2.main := by
  intro H V _ _ _ _ _ _ _ _ π hu hsm had hfin
  have h1 : ∀ f, can π f = 0 ↔ π f = 0 := by
    intro f
    constructor
    · intro h
      ext v
      let Φ : H →ₗ[ℂ] V :=
        { toFun := fun g => π g v
          map_add' := fun a b => by rw [map_add]; rfl
          map_smul' := fun c a => by rw [hsm]; rfl }
      have hΦ : Φ ∈ Homs π := fun a b => by
        change π (a * b) v = π a (π b v)
        rw [map_mul]; rfl
      exact congrArg (fun A => A (⟨Φ, hΦ⟩ : Homs π)) h
    · intro h
      ext Φ
      obtain ⟨e, he⟩ := hu f
      change Φ.1 f = 0
      rw [← he, Φ.2 f e, h]; rfl
  refine ⟨h1, ?_⟩
  haveI : ∀ f, FiniteDimensional ℂ (LinearMap.range (π f)) := hfin
  haveI hfin2 : ∀ f g, FiniteDimensional ℂ (LinearMap.range (π f * π g)) := fun f g =>
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range (π g) (π f))
  let B₀ : H →ₗ[ℂ] H →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun f g => frTrace (π f * π (star g)))
    (fun a b g => by rw [map_add, add_mul, frTrace_add])
    (fun c a g => by rw [hsm, smul_mul_assoc, frTrace_smul]; rfl)
    (fun a g g' => by rw [star_add, map_add, mul_add, frTrace_add])
    (fun c a g => by rw [star_smul, hsm, mul_smul_comm, frTrace_smul]; rfl)
  obtain ⟨s, hs⟩ := (can π).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  have hs' : ∀ x, (can π).rangeRestrict (s x) = x := fun x => congrArg (fun A => A x) hs
  have key : ∀ f, π (s ((can π).rangeRestrict f)) = π f := by
    intro f
    have h2 : can π (s ((can π).rangeRestrict f) - f) = 0 := by
      have := congrArg Subtype.val (hs' ((can π).rangeRestrict f))
      rw [map_sub]; exact sub_eq_zero.2 this
    have h3 := (h1 _).1 h2
    rw [map_sub] at h3
    exact sub_eq_zero.1 h3
  have kstar : ∀ f g, π f = π g → π (star f) = π (star g) := by
    intro f g h
    ext v
    refine ext_inner_right ℂ fun w => ?_
    rw [had, had, h]
  let B : LinearMap.range (can π) →ₗ[ℂ] LinearMap.range (can π) →ₗ⋆[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun x y => B₀ (s x) (s y))
      (fun a b g => by rw [map_add, map_add]; rfl) (fun c a g => by rw [map_smul, map_smul]; rfl)
      (fun a b g => by rw [map_add, map_add]) (fun c a g => by rw [map_smul, LinearMap.map_smulₛₗ])
  have hB : ∀ f₁ f₂, frTrace (π f₁ * π (star f₂)) = B ((can π).rangeRestrict f₁) ((can π).rangeRestrict f₂) := by
    intro f₁ f₂
    change _ = frTrace (π (s ((can π).rangeRestrict f₁)) * π (star (s ((can π).rangeRestrict f₂))))
    rw [key, kstar _ _ (key f₂)]
  refine ⟨B, hB, ?_, ?_⟩
  · intro B' hB'
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [← hs' x, ← hs' y, ← hB, ← hB']
  · intro x hx
    change 0 < (frTrace (π (s x) * π (star (s x)))).re ∧ (frTrace (π (s x) * π (star (s x)))).im = 0
    refine frTrace_pos _ _ (had _) fun h0 => hx ?_
    have := (h1 _).2 h0
    rw [← hs' x]
    exact Subtype.ext this
