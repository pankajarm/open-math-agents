import OMAStatements.S_mo_297347_c2
import Mathlib

namespace P297347
open OMA.S_mo_297347_c2 NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  [Algebra (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]
  {E V : Type} [Field E] [AddCommGroup V] [Module E V] {r : Representation E (G K) V}

lemma loc (hr : Smooth r) (L : Module.Dual E V) (x : V) :
    IsLocallyConstant (fun g : G K => L (r g x)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun y => g⁻¹ * y) ⁻¹' {y | r y x = x}, (hr x).preimage (continuous_const_mul _), ?_, ?_⟩
  · simp
  · intro y hy
    have h1 : r (g⁻¹ * y) x = x := hy
    have h2 : r y x = r g (r (g⁻¹ * y) x) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    change L (r y x) = L (r g x)
    rw [h2, h1]

noncomputable def mk (hr : Smooth r) (L : Inv K v r) : V →ₗ[E] Fun K v E where
  toFun x := ⟨fun g => L.1 (r g x), loc hr L.1 x, fun c y => by
    change L.1 (r (res K v c * y) x) = L.1 (r y x)
    rw [map_mul, Module.End.mul_apply]; exact L.2 c _⟩
  map_add' x y := by ext g; simp
  map_smul' a x := by ext g; simp

lemma mk_mem (hr : Smooth r) (L : Inv K v r) : mk hr L ∈ HomG K v r := fun g x y => by
  change L.1 (r y (r g x)) = L.1 (r (y * g) x)
  rw [map_mul, Module.End.mul_apply]

noncomputable def ev : HomG K v r →ₗ[E] Inv K v r where
  toFun S := ⟨{ toFun := fun x => (S.1 x).1 1
                map_add' := fun x y => by simp
                map_smul' := fun a x => by simp }, fun c x => by
    change (S.1 (r (res K v c) x)).1 1 = (S.1 x).1 1
    rw [S.2 _ x 1, one_mul]
    have := (S.1 x).2.2 c 1
    rwa [mul_one] at this⟩
  map_add' S S' := by ext x; rfl
  map_smul' a S := by ext x; rfl

noncomputable def eqv (hr : Smooth r) : HomG K v r ≃ₗ[E] Inv K v r :=
  { ev with
    invFun := fun L => ⟨mk hr L, mk_mem hr L⟩
    left_inv := fun S => by
      ext x g
      change (S.1 (r g x)).1 1 = (S.1 x).1 g
      rw [S.2 g x 1, one_mul]
    right_inv := fun L => by
      ext x
      change L.1 (r 1 x) = L.1 x
      simp }

end P297347

theorem OMA.solution : type_of% @OMA.S_mo_297347_c2.main := by
  intro K _ _ v _ _ E V _ _ _ r hr
  refine ⟨⟨P297347.eqv hr, fun S x => rfl⟩, fun hi => ⟨?_, ?_⟩⟩
  · rintro ⟨S, hS, hinj⟩
    refine ⟨(P297347.eqv hr ⟨S, hS⟩).1, (P297347.eqv hr ⟨S, hS⟩).2, fun h0 => ?_⟩
    have h1 : P297347.eqv hr ⟨S, hS⟩ = 0 := Subtype.ext h0
    have h2 : S = 0 := congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 h1)
    haveI := hi.1
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx (hinj (by rw [h2]; rfl))
  · rintro ⟨L, hL, h0⟩
    have hm := P297347.mk_mem hr ⟨L, hL⟩
    refine ⟨P297347.mk hr ⟨L, hL⟩, hm, LinearMap.ker_eq_bot.1 ?_⟩
    rcases hi.2 (LinearMap.ker (P297347.mk hr ⟨L, hL⟩)) (fun g x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      ext y
      have := hm g x y
      rw [hx] at this
      exact this) with h | h
    · exact h
    · exfalso
      apply h0
      ext x
      have h1 : x ∈ LinearMap.ker (P297347.mk hr ⟨L, hL⟩) := by rw [h]; trivial
      have h2 := congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 h1)) 1
      have h3 : L (r 1 x) = 0 := h2
      simpa using h3
