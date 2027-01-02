import OMAStatements.S_mo_144021_c2
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open OMA.S_mo_144021_c2

private lemma nonzero {n m : ℕ} [NeZero m] {x : Fin n → ℚ}
    (hx : Function.Injective x) {y : Edge n → K} (hy : Fibre x m y) (e : Edge n) :
    y e ≠ 0 := by
  intro hz
  have h := hy e
  rw [hz,zero_pow (NeZero.ne _)] at h
  have he : x e.val.1 = x e.val.2 := by exact_mod_cast sub_eq_zero.mp h.symm
  exact e.prop.ne (hx he)

private lemma conjugation {n m : ℕ} [NeZero m] (g : K ≃ₐ[ℚ] K)
    (y : Edge n → K) (t : Deck n m) :
    g ∘ shift t y = shift (t ^ (χ m g).val) (g ∘ y) := by
  funext e
  simp only [Function.comp_apply,shift,map_mul,Pi.pow_apply,Subgroup.coe_pow,
    Units.val_pow_eq_pow_val]
  congr 1
  exact modularCyclotomicCharacter.spec (L := K)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity K m) g.toRingEquiv (t e).prop

theorem OMA.solution : type_of% @OMA.S_mo_144021_c2.main := by
  intro n m _ _ x hn hx
  constructor
  · have h (e : Edge n) : ∃ z : K, z^m = (x e.val.1 : K) - (x e.val.2 : K) :=
      IsAlgClosed.exists_pow_nat_eq _ (NeZero.pos m)
    exact ⟨fun e => (h e).choose,fun e => (h e).choose_spec⟩
  intro y hy
  refine ⟨?_,?_,?_⟩
  · intro t e
    rw [shift,mul_pow,(mem_rootsOfUnity' m _).mp (t e).prop,one_mul,hy]
  · intro z hz
    let t (e : Edge n) : rootsOfUnity m K :=
      ⟨Units.mk0 (z e / y e) (div_ne_zero (nonzero hx hz e) (nonzero hx hy e)),by
        apply (mem_rootsOfUnity' m _).mpr
        change (z e / y e)^m = 1
        rw [div_pow,hz,← hy,div_self (pow_ne_zero _ (nonzero hx hy e))]⟩
    have ht : shift t y = z := funext fun e => div_mul_cancel₀ _ (nonzero hx hy e)
    refine ⟨t,ht,?_⟩
    intro u hu
    funext e
    apply Subtype.ext
    apply Units.ext
    exact mul_right_cancel₀ (nonzero hx hy e) (congrFun (hu.trans ht.symm) e)
  intro g
  refine ⟨?_,conjugation g y,?_⟩
  · intro e
    rw [Function.comp_apply,← map_pow,hy,map_sub,map_ratCast,map_ratCast]
  constructor
  · intro h
    let e : Edge n := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
    symm
    apply modularCyclotomicCharacter.unique (L := K)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity K m) g.toRingEquiv
    intro a ha
    have he := congrFun (h (fun _ => ⟨a,ha⟩)) e
    change g (a.val * y e) = a.val * g (y e) at he
    rw [map_mul] at he
    rw [ZMod.val_one,pow_one]
    exact mul_right_cancel₀ ((map_ne_zero g).mpr (nonzero hx hy e)) he
  · intro h t
    rw [conjugation,h,ZMod.val_one,pow_one]
