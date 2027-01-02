import OMAStatements.S_mo_420651_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Module.Pi

open OMA.S_mo_420651_c2


variable {H : Type} [Group H] [TopologicalSpace H]

private theorem spherical (B C : Subgroup H) (χ : B →* ℂ)
    (ho : IsOpen (C : Set H)) (dec : ∀ x : H, ∃ b : B, ∃ k : C, x = b.val * k.val)
    (triv : ∀ b : B, b.val ∈ C → χ b = 1) :
    ∃ f, Induced B χ f ∧ (∀ x : H, ∀ k : C, f (x*k.val) = f x) ∧
      (∀ b : B, ∀ k : C, f (b.val * k.val) = χ b) := by
  have hx := dec
  choose a u hu using hx
  let f : H → ℂ := fun x => χ (a x)
  have form (b : B) (k : C) : f (b.val * k.val) = χ b := by
    let y := b.val * k.val
    have e : b.val * k.val = (a y).val * (u y).val := hu y
    have h : (b⁻¹ * a y : B).val ∈ C := by
      have eq : b.val⁻¹ * (a y).val = k.val * (u y).val⁻¹ := by
        rw [← mul_inv_eq_iff_eq_mul.mpr e, ← mul_assoc, inv_mul_cancel_left]
      change b.val⁻¹ * (a y).val ∈ C
      rw [eq]
      exact C.mul_mem k.property (C.inv_mem (u y).property)
    have hc := congrArg (fun t => χ b * t) (triv _ h)
    rw [← map_mul, mul_inv_cancel_left, mul_one] at hc
    exact hc
  have right (x : H) (k : C) : f (x*k.val) = f x := by
    obtain ⟨b,l,rfl⟩ := dec x
    rw [mul_assoc, form b l]
    exact form b (l*k)
  refine ⟨f,⟨?_,C,ho,right⟩,right,form⟩
  intro b x
  obtain ⟨a',k,rfl⟩ := dec x
  rw [← mul_assoc,form a' k,← map_mul]
  exact form (b*a') k

private theorem average {V C W : Type} [Group C] [TopologicalSpace C] [CompactSpace C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : C →* Module.End ℂ V) (T : V →ₗ[ℂ] W) (w : W) (u : V)
    (hs : IsLocallyConstant fun k => ρ k u)
    (hT : ∀ k, T (ρ k u) = w) : ∃ v : V, (∀ k, ρ k v = v) ∧ T v = w := by
  classical
  let S := hs.range_finite.toFinset
  have mem (v : V) : v ∈ S ↔ ∃ k, ρ k u = v := hs.range_finite.mem_toFinset
  have hc : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr ⟨ρ 1 u,(mem _).2 ⟨1,rfl⟩⟩).ne'
  refine ⟨(S.card : ℂ)⁻¹ • ∑ v ∈ S, v, ?_, ?_⟩
  · intro k
    rw [map_smul,map_sum]
    congr 1
    apply Finset.sum_bij (fun v _ => ρ k v)
    · intro v hv
      obtain ⟨a,rfl⟩ := (mem v).mp hv
      exact (mem _).mpr ⟨k*a,by rw [map_mul,Module.End.mul_apply]⟩
    · intro v _ z _ eq
      have e := congrArg (ρ k⁻¹) eq
      simpa only [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,
        Module.End.one_apply] using e
    · intro v hv
      obtain ⟨a,rfl⟩ := (mem v).mp hv
      exact ⟨ρ (k⁻¹ * a) u,(mem _).mpr ⟨_,rfl⟩,by
        rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left]⟩
    · exact fun _ _ => rfl
  · have h : ∑ x ∈ S, T x = ∑ _x ∈ S, w := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      obtain ⟨k,rfl⟩ := (mem x).1 hx
      exact hT k
    rw [map_smul,map_sum,h,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hc]

theorem OMA.solution : type_of% @OMA.S_mo_420651_c2.main := by
  intro G H V _ _ _ _ _ ι K B χ π T C _ ho hc dec triv simple nonzero into equiv smooth
  obtain ⟨f,hf,right,form⟩ := spherical B C χ ho dec triv
  have hr : f ∈ LinearMap.range T := by
    apply simple (LinearMap.range T) (mt LinearMap.range_eq_bot.mp nonzero) _ _ f hf
    · rintro _ ⟨u,rfl⟩
      exact into u
    · rintro _ ⟨u,rfl⟩ g
      exact ⟨π (ι g) u,funext (equiv g u)⟩
  obtain ⟨u,hu⟩ := hr
  let ρ : C →* Module.End ℂ V := (π.comp ι).comp C.subtype
  let cpt : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have images (k : C) : T (ρ k u) = f := by
    funext x
    change T (π (ι k.val) u) x = _
    rw [equiv,hu,right]
  obtain ⟨v,hv,tv⟩ := average ρ T f u (smooth u) images
  have one : T v 1 = 1 := by
    rw [tv]
    simpa using form (1 : B) (1 : C)
  refine ⟨v, ?_,hv,one,by rw [tv]; exact form,?_⟩
  · intro e
    simp [e] at one
  · intro g hg fixed
    funext x
    obtain ⟨b,k,rfl⟩ := dec x
    have z := fixed 1 k
    rw [one_mul] at z
    rw [hg.1, z, Pi.smul_apply, tv, form, smul_eq_mul, mul_comm]

