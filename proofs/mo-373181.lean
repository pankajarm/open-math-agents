import OMAStatements.S_mo_373181
import Mathlib

-- Credit: @pankajarm

open scoped Cyclotomic

open Polynomial in
theorem OMA.r373181_red {R S : Type*} [CommRing R] [IsDomain R] [Field S] (n : ℕ) [NeZero n]
    (f : R →+* S) (ζ : R) (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : S)) :
    IsPrimitiveRoot (f ζ) n := by
  have : NeZero (n : S) := ⟨hn.ne_zero⟩
  rw [← isRoot_cyclotomic_iff]
  have h := hζ.isRoot_cyclotomic (NeZero.pos n)
  have := h.map (f := f)
  rwa [map_cyclotomic] at this

theorem OMA.r373181_exp {S : Type*} [Field S] (n : ℕ) [NeZero n] (x : S)
    (hx : IsPrimitiveRoot x n) (a p : ℕ) (ha : a < n) (h : x ^ a = x ^ p) : a = p % n := by
  apply hx.pow_inj ha (Nat.mod_lt _ (NeZero.pos n))
  rw [h]
  conv_lhs => rw [← Nat.div_add_mod p n, pow_add, pow_mul, hx.pow_eq_one, one_pow, one_mul]

theorem OMA.r373181_aux (R L S U : Type*) [CommRing R] [IsDomain R] [Field L] [Algebra ℚ L]
      [Field S] [Field U] (n p q : ℕ) [NeZero n]
      [IsCyclotomicExtension {n} ℚ L] (ι : R →+* L)
      (redP : R →+* S) (redQ : R →+* U) (ζ zp zq : R)
      (σ τ : L ≃ₐ[ℚ] L)
    (hζ : IsPrimitiveRoot ζ n) (hζL : IsPrimitiveRoot (ι ζ) n)
    (hS : IsUnit (n : S)) (hU : IsUnit (n : U))
    (hp : ι zp = σ (ι ζ)) (hq : ι zq = τ (ι ζ))
    (hι : Function.Injective ι)
    (hP : redP zp = redP ζ ^ p) (hQ : redQ zq = redQ ζ ^ q)
    (hpq : p ≡ q [MOD n]) : σ = τ := by
  obtain ⟨a, ha, hax⟩ := hζL.eq_pow_of_pow_eq_one (ξ := σ (ι ζ))
    (by rw [← map_pow, hζL.pow_eq_one, map_one])
  obtain ⟨b, hb, hbx⟩ := hζL.eq_pow_of_pow_eq_one (ξ := τ (ι ζ))
    (by rw [← map_pow, hζL.pow_eq_one, map_one])
  have hza : zp = ζ ^ a := hι (by rw [hp, map_pow, hax])
  have hzb : zq = ζ ^ b := hι (by rw [hq, map_pow, hbx])
  rw [hza, map_pow] at hP
  rw [hzb, map_pow] at hQ
  have ea := OMA.r373181_exp n _ (OMA.r373181_red n redP ζ hζ hS) a p ha hP
  have eb := OMA.r373181_exp n _ (OMA.r373181_red n redQ ζ hζ hU) b q hb hQ
  have hab : a = b := by rw [ea, eb]; exact hpq
  have heq : σ (ι ζ) = τ (ι ζ) := by rw [← hax, ← hbx, hab]
  have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζL
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top htop
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  simpa using heq

theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro R L S U _ _ _ _ _ _ n p q _ _ ι redP redQ ζ zp zq σ τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact OMA.r373181_aux R L S U n p q ι redP redQ ζ zp zq σ τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
