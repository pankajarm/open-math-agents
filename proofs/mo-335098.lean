import OMAStatements.S_mo_335098
import Mathlib

namespace OMA_H_S
open Polynomial

theorem cyc (f : ℕ) (hf : 0 < f) (ζ : ℂ) (h : IsPrimitiveRoot ζ f) (a : ℂ) :
    ∏ j ∈ Finset.range f, (1 - C (ζ ^ j * a) * X) = 1 - C (a ^ f) * X ^ f := by
  apply Polynomial.funext
  intro x
  have key := h.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) (a * x) hf
  have img : (Polynomial.nthRootsFinset f (1:ℂ)) = (Finset.range f).image (fun j => ζ ^ j) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
      rw [Polynomial.mem_nthRootsFinset hf, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
    · rw [h.card_nthRootsFinset, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj e
      exact h.pow_inj (by simpa using hi) (by simpa using hj) e
  rw [img, Finset.prod_image] at key
  · simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    rw [one_pow, mul_pow] at key
    rw [key]
    exact Finset.prod_congr rfl (fun j _ => by ring)
  · intro i hi j hj e
    exact h.pow_inj (by simpa using hi) (by simpa using hj) e

end OMA_H_S

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_335098.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf ζ h
    simpa using OMA_H_S.cyc f hf ζ h 1
  · intro n _ g d α f
    classical
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hcard : Nat.card (Multiplicative (ZMod n) →* ℂˣ) = n := by
      rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
      simp
    have : Finite (Multiplicative (ZMod n) →* ℂˣ) := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite (Multiplicative (ZMod n) →* ℂˣ)
    refine ⟨Finset.univ, fun _ => Finset.mem_univ _, by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard], ?_⟩
    have hf : 0 < f := orderOf_pos g
    let ev : (Multiplicative (ZMod n) →* ℂˣ) →* ℂˣ :=
      { toFun := fun χ => χ g, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
    set ζ := Complex.exp (2 * Real.pi * Complex.I / f)
    have hpow : ∀ χ, (ev χ) ^ f = 1 := by
      intro χ
      show (χ g) ^ f = 1
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    have hsurj : ∀ y : ℂˣ, y ∈ ev.range ↔ y ^ f = 1 := by
      have hle : ev.range ≤ rootsOfUnity f ℂ := by
        rintro y ⟨χ, rfl⟩
        exact hpow χ
      have : NeZero f := ⟨hf.ne'⟩
      have heq : ev.range = rootsOfUnity f ℂ := by
        apply Subgroup.eq_of_le_of_card_ge hle
        rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ f]
        have : Finite ev.range := Finite.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective
        have hex : Monoid.exponent ev.range ∣ Monoid.exponent ev.range := dvd_rfl
        have hg : g ^ Nat.card ev.range = 1 := by
          by_contra hne
          obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative (ZMod n)) ℂ hne
          apply hχ
          have := pow_card_eq_one' (G := ev.range) (x := ⟨ev χ, χ, rfl⟩)
          have := congrArg Subtype.val this
          rw [map_pow]
          simpa [ev] using this
        exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_of_pow_eq_one hg)
      intro y
      rw [heq]
      rfl
    have hr : Nat.card ev.range = f := by
      have : NeZero f := ⟨hf.ne'⟩
      have : ev.range = rootsOfUnity f ℂ := by
        ext y; rw [hsurj]; rfl
      rw [this, HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ f]
    have hfib : ∀ y ∈ Finset.univ.image ev, (Finset.univ.filter (fun χ => ev χ = y)).card = n / f := by
      have hconst : ∀ y ∈ Finset.univ.image ev, (Finset.univ.filter (fun χ => ev χ = y)).card
          = (Finset.univ.filter (fun χ => ev χ = 1)).card := by
        intro y hy
        obtain ⟨χ0, _, rfl⟩ := Finset.mem_image.1 hy
        refine Finset.card_bij' (fun χ _ => χ * χ0⁻¹) (fun χ _ => χ * χ0) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rw [map_mul, ha, ← map_mul]; exact (congrArg ev (mul_inv_cancel χ0)).trans (map_one ev)
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rw [map_mul, ha, one_mul]
        · intro a _; exact inv_mul_cancel_right a χ0
        · intro a _; exact mul_inv_cancel_right a χ0
      have himg : (Finset.univ.image ev).card = f := by
        rw [← hr, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq, MonoidHom.coe_range,
          ← Set.ncard_coe_finset]
        simp
      have hsum := Finset.card_eq_sum_card_image ev Finset.univ
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, himg, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcard, smul_eq_mul] at hsum
      intro y hy
      rw [hconst y hy]
      exact (Nat.div_eq_of_eq_mul_right hf hsum).symm
    let P : ℂ → ℂ[X] := fun z => ∏ i : Fin d, (1 - C (z * α i) * X)
    show ∏ χ, P (ev χ : ℂ) = _
    rw [Finset.prod_comp (fun y : ℂˣ => P (y:ℂ)) ev,
      Finset.prod_congr rfl (fun y hy => by rw [hfib y hy]), Finset.prod_pow, Finset.prod_pow]
    congr 1
    have himg : (Finset.univ.image ev).image (fun y : ℂˣ => (y:ℂ)) = (Finset.range f).image (fun j => ζ ^ j) := by
      have : NeZero f := ⟨hf.ne'⟩
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨y, ⟨χ, rfl⟩, rfl⟩
        have : ((ev χ : ℂ)) ^ f = 1 := by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
        exact hζ.eq_pow_of_pow_eq_one this
      · rintro ⟨j, _, rfl⟩
        have hu : IsUnit (ζ ^ j) := (hζ.isUnit hf.ne').pow j
        have : hu.unit ∈ ev.range := by
          rw [hsurj]; ext
          rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        obtain ⟨χ, hχ⟩ := this
        exact ⟨hu.unit, ⟨χ, hχ⟩, rfl⟩
    rw [← Finset.prod_image (f := P) (g := fun y : ℂˣ => (y:ℂ)) (fun a _ b _ e => Units.ext e), himg,
      Finset.prod_image]
    · simp only [P]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl (fun i _ => OMA_H_S.cyc f hf ζ hζ (α i))
    · intro i hi j hj e
      exact hζ.pow_inj (by simpa using hi) (by simpa using hj) e
  · intro d α
    refine ⟨?_, ?_⟩
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => by ring)
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => by rw [map_pow]; ring)
